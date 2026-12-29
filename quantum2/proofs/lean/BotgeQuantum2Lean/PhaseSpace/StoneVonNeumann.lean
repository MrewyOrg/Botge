/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.WeylHeisenberg

/-!
# Stone–von Neumann Uniqueness via the Gaussian Vacuum Projection

Constructs the integrated Gaussian vacuum projection for any continuous Weyl system
`W : WeylSystem V H`:
`P_W ψ = (2π)^{-n} ∫_{V×V} e^{-(‖q‖² + ‖p‖²)/4} W(q, p) ψ dq dp`,
and establishes:

* `vacuumProj_adjoint`: `P_W* = P_W`.
* `vacuumProj_comp_op_comp_vacuumProj`: Master twisted-convolution identity
  `P_W W(a) P_W = e^{-(‖a.1‖² + ‖a.2‖²)/4} P_W`, hence `P_W² = P_W`.
* `vacuumProj_ne_zero`: `P_W ≠ 0` on any nontrivial Hilbert space (by iterated Fourier inversion).
* `schrodingerWeyl_isIrreducible` and `schur_schrodingerWeyl`.
* `cyclicIntertwiner`, `iSup_cyclicSubspace_eq_top`, and `stone_von_neumann_irreducible`.
* `thm_stone_von_neumann`: bundled theorem mapped to `thm:q2-stone-von-neumann`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.PhaseSpace

section VacuumProjection

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Gaussian phase-space weight `e^{-(‖q‖² + ‖p‖²)/4}`. -/
def phaseGauss (z : V × V) : ℝ :=
  Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 4)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phaseGauss_pos (z : V × V) : 0 < phaseGauss z := Real.exp_pos _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phaseGauss_neg (z : V × V) : phaseGauss (-z) = phaseGauss z := by
  simp [phaseGauss]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_phaseGauss : Continuous (phaseGauss (V := V)) := by
  unfold phaseGauss; fun_prop

theorem integrable_phaseGauss : Integrable (phaseGauss (V := V)) volume := by
  have h1 : Integrable (fun x : V => Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := V) (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
    refine hc.norm.congr ?_
    filter_upwards with x
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  refine (h1.mul_prod h1).congr ?_
  filter_upwards with z
  unfold phaseGauss
  rw [← Real.exp_add]
  congr 1; ring

theorem integral_phaseGauss :
    ∫ z : V × V, phaseGauss z = (4 * Real.pi) ^ Module.finrank ℝ V := by
  set n := Module.finrank ℝ V
  have h1 : ∫ x : V, Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (b := (1 / 4 : ℝ))
      (by norm_num)
    rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring] at h
    exact h
  have heq : (phaseGauss (V := V)) =
      fun z : V × V => Real.exp (-(1 / 4 : ℝ) * ‖z.1‖ ^ 2) *
        Real.exp (-(1 / 4 : ℝ) * ‖z.2‖ ^ 2) := by
    ext z; unfold phaseGauss; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  change ∫ z : V × V, Real.exp (-(1 / 4 : ℝ) * ‖z.1‖ ^ 2) *
      Real.exp (-(1 / 4 : ℝ) * ‖z.2‖ ^ 2) ∂(volume.prod volume) = (4 * Real.pi) ^ n
  rw [MeasureTheory.integral_prod_mul (f := fun x : V => Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2))
    (g := fun y : V => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)), h1, ← Real.rpow_add (by positivity)]
  convert Real.rpow_natCast (4 * Real.pi) n using 2
  ring

theorem integrable_vacuumIntegrand (W : WeylSystem V H) (ψ : H) :
    Integrable (fun z : V × V => (phaseGauss z : ℂ) • W.op z ψ) volume := by
  have hcont : Continuous fun z : V × V => (phaseGauss z : ℂ) • W.op z ψ :=
    (Complex.continuous_ofReal.comp continuous_phaseGauss).smul (W.strongCont ψ)
  refine (integrable_phaseGauss.mul_const ‖ψ‖).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (phaseGauss_pos z).le, W.norm_op_apply]

/-- Pointwise evaluation of the Gaussian vacuum projection `P_W ψ`. -/
def vacuumProjApply (W : WeylSystem V H) (ψ : H) : H :=
  (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) •
    ∫ z : V × V, (phaseGauss z : ℂ) • W.op z ψ

theorem norm_vacuumProjApply_le (W : WeylSystem V H) (ψ : H) :
    ‖vacuumProjApply W ψ‖ ≤ (2 : ℝ) ^ Module.finrank ℝ V * ‖ψ‖ := by
  set n := Module.finrank ℝ V
  unfold vacuumProjApply
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    (2 * Real.pi)⁻¹ ^ n * ‖∫ z : V × V, (phaseGauss z : ℂ) • W.op z ψ‖
      ≤ (2 * Real.pi)⁻¹ ^ n * ∫ z : V × V, ‖(phaseGauss z : ℂ) • W.op z ψ‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ = (2 * Real.pi)⁻¹ ^ n * ∫ z : V × V, phaseGauss z * ‖ψ‖ := by
        congr 1; congr 1 with z
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (phaseGauss_pos z).le,
          W.norm_op_apply]
    _ = ((2 * Real.pi)⁻¹ ^ n * (4 * Real.pi) ^ n) * ‖ψ‖ := by
        rw [integral_mul_const, integral_phaseGauss, mul_assoc]
    _ = (2 : ℝ) ^ n * ‖ψ‖ := by
        congr 1; rw [← mul_pow]; congr 1
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]; ring

/-- The bounded Gaussian vacuum projection operator `P_W ∈ B(H)` of a Weyl system `W`. -/
def vacuumProj (W : WeylSystem V H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := vacuumProjApply W
      map_add' := fun u v => by
        unfold vacuumProjApply
        simp_rw [map_add, smul_add]
        rw [integral_add (integrable_vacuumIntegrand W u) (integrable_vacuumIntegrand W v),
          smul_add]
      map_smul' := fun c u => by
        unfold vacuumProjApply
        simp_rw [map_smul, smul_comm _ c]
        rw [integral_smul, smul_comm]
        rfl }
    ((2 : ℝ) ^ Module.finrank ℝ V)
    (norm_vacuumProjApply_le W)

theorem vacuumProj_apply (W : WeylSystem V H) (ψ : H) :
    vacuumProj W ψ =
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) •
        ∫ z : V × V, (phaseGauss z : ℂ) • W.op z ψ := rfl

theorem inner_vacuumProj_right (W : WeylSystem V H) (φ ψ : H) :
    ⟪φ, vacuumProj W ψ⟫_ℂ =
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
        ∫ z : V × V, (phaseGauss z : ℂ) * ⟪φ, W.op z ψ⟫_ℂ := by
  rw [vacuumProj_apply, inner_smul_right]
  congr 1
  have h := (innerSL ℂ φ).integral_comp_comm (integrable_vacuumIntegrand W ψ)
  simpa [innerSL_apply_apply, inner_smul_right] using h.symm

/-- `P_W` is self-adjoint: `P_W* = P_W`. -/
theorem vacuumProj_adjoint (W : WeylSystem V H) : (vacuumProj W).adjoint = vacuumProj W := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (vacuumProj W) (vacuumProj W)).mpr fun φ ψ => ?_
  rw [inner_vacuumProj_right]
  have hleft : ⟪vacuumProj W φ, ψ⟫_ℂ = star ⟪ψ, vacuumProj W φ⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hleft, inner_vacuumProj_right, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hconj := (Complex.conjCLE.integral_comp_comm
    (μ := (volume : Measure (V × V)))
    (φ := fun z : V × V => (phaseGauss z : ℂ) * ⟪ψ, W.op z φ⟫_ℂ)).symm
  change _ * (starRingEnd ℂ) (∫ z : V × V, (phaseGauss z : ℂ) * ⟪ψ, W.op z φ⟫_ℂ) = _
  rw [show (starRingEnd ℂ) (∫ z : V × V, (phaseGauss z : ℂ) * ⟪ψ, W.op z φ⟫_ℂ) =
      ∫ z : V × V, (starRingEnd ℂ) ((phaseGauss z : ℂ) * ⟪ψ, W.op z φ⟫_ℂ) from hconj]
  congr 1
  have hcongr : ∫ z : V × V, (starRingEnd ℂ) ((phaseGauss z : ℂ) * ⟪ψ, W.op z φ⟫_ℂ) =
      ∫ z : V × V, (phaseGauss z : ℂ) * ⟪W.op z φ, ψ⟫_ℂ := by
    congr 1 with z
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [hcongr]
  have hmp_neg : MeasurePreserving (Neg.neg : V × V → V × V) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure V)).prod
      (Measure.measurePreserving_neg (volume : Measure V))
  have hneg : ∫ z : V × V, (phaseGauss z : ℂ) * ⟪W.op z φ, ψ⟫_ℂ =
      ∫ z : V × V, (phaseGauss (-z) : ℂ) * ⟪W.op (-z) φ, ψ⟫_ℂ :=
    (hmp_neg.integral_comp (MeasurableEquiv.neg (V × V)).measurableEmbedding
      (fun z : V × V => (phaseGauss z : ℂ) * ⟪W.op z φ, ψ⟫_ℂ)).symm
  rw [hneg]
  congr 1 with z
  rw [phaseGauss_neg, W.inner_op_left, neg_neg]

/-- Any bounded operator commuting with all `W(z)` commutes with `P_W`. -/
theorem commute_vacuumProj (W : WeylSystem V H) (T : H →L[ℂ] H)
    (hT : ∀ z : V × V, T ∘L W.op z = W.op z ∘L T) :
    T ∘L vacuumProj W = vacuumProj W ∘L T := by
  ext ψ : 1
  simp only [ContinuousLinearMap.comp_apply, vacuumProj_apply, map_smul]
  congr 1
  rw [← T.integral_comp_comm (integrable_vacuumIntegrand W ψ)]
  congr 1 with z
  rw [map_smul]
  congr 1
  exact congrArg (fun S : H →L[ℂ] H => S ψ) (hT z)

/-- Exact twisted Gaussian integral including the `σ(a, u)` phase from the CCR. -/
theorem integral_twisted_phaseGauss_ccr (a u : V × V) :
    ∫ z : V × V,
        (phaseGauss z : ℂ) * (phaseGauss (u - a - z) : ℂ) *
          Complex.exp (-(Complex.I / 2) *
            ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) : ℂ) *
        Complex.exp (-((‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 : ℝ) : ℂ) / 4) *
        (phaseGauss u : ℂ) := by
  set n := Module.finrank ℝ V
  have hadd_inv : (volume : Measure (V × V)).IsAddRightInvariant := by
    change (Measure.prod (volume : Measure V) (volume : Measure V)).IsAddRightInvariant
    infer_instance
  have hshift := (integral_add_right_eq_self (μ := (volume : Measure (V × V)))
    (fun z : V × V => (phaseGauss z : ℂ) * (phaseGauss (u - a - z) : ℂ) *
      Complex.exp (-(Complex.I / 2) * ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)))
    ((1 / 2 : ℝ) • (u - a))).symm
  rw [hshift]
  have hrewrite : ∀ v : V × V,
      (phaseGauss (v + (1 / 2 : ℝ) • (u - a)) : ℂ) *
        (phaseGauss (u - a - (v + (1 / 2 : ℝ) • (u - a))) : ℂ) *
        Complex.exp (-(Complex.I / 2) *
          ((sympForm (v + (1 / 2 : ℝ) • (u - a)) (u + a) + sympForm a u : ℝ) : ℂ)) =
      Complex.exp (-((‖u.1 - a.1‖ ^ 2 + ‖u.2 - a.2‖ ^ 2 : ℝ) : ℂ) / 8) *
        (Complex.exp (-(1 / 2 : ℂ) * (‖v.1‖ ^ 2 : ℂ) +
            (-(Complex.I / 2)) * (⟪u.2 + a.2, v.1⟫_ℝ : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (‖v.2‖ ^ 2 : ℂ) +
            (Complex.I / 2) * (⟪u.1 + a.1, v.2⟫_ℝ : ℂ))) := by
    intro v
    have hpg : ∀ (x y : V),
        ‖x + (1 / 2 : ℝ) • y‖ ^ 2 + ‖y - (x + (1 / 2 : ℝ) • y)‖ ^ 2 =
          2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 / 2 := fun x y => by
      have hy : y - (x + (1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • y - x := by module
      rw [hy, norm_add_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (by positivity), inner_smul_right, inner_smul_left]
      simp only [real_inner_comm y x, map_div₀, map_one, map_ofNat]
      ring
    have hsymp_v : sympForm (v + (1 / 2 : ℝ) • (u - a)) (u + a) + sympForm a u =
        ⟪u.2 + a.2, v.1⟫_ℝ - ⟪u.1 + a.1, v.2⟫_ℝ := by
      rw [sympForm_add_left, sympForm_smul_left, sympForm_sub_left, sympForm_add_right,
        sympForm_add_right, sympForm_add_right, sympForm_self, sympForm_self,
        zero_add, add_zero, sympForm_skew a u]
      have hs : sympForm u a = -sympForm a u := sympForm_skew u a
      unfold sympForm
      rw [real_inner_comm v.1 (u.2 + a.2), real_inner_comm v.2 (u.1 + a.1),
        inner_add_right, inner_add_right]
      ring
    unfold phaseGauss
    simp only [Complex.ofReal_exp, ← Complex.exp_add, Prod.fst_add, Prod.fst_sub,
      Prod.snd_add, Prod.snd_sub]
    congr 1
    have h1 : (‖v.1 + (1 / 2 : ℝ) • (u.1 - a.1)‖ ^ 2 +
        ‖u.1 - a.1 - (v.1 + (1 / 2 : ℝ) • (u.1 - a.1))‖ ^ 2 : ℝ) =
        2 * ‖v.1‖ ^ 2 + ‖u.1 - a.1‖ ^ 2 / 2 := hpg v.1 (u.1 - a.1)
    have h2 : (‖v.2 + (1 / 2 : ℝ) • (u.2 - a.2)‖ ^ 2 +
        ‖u.2 - a.2 - (v.2 + (1 / 2 : ℝ) • (u.2 - a.2))‖ ^ 2 : ℝ) =
        2 * ‖v.2‖ ^ 2 + ‖u.2 - a.2‖ ^ 2 / 2 := hpg v.2 (u.2 - a.2)
    rw [hsymp_v]
    have h1c : (‖v.1 + (1 / 2 : ℝ) • (u.1 - a.1)‖ ^ 2 +
        ‖u.1 - a.1 - (v.1 + (1 / 2 : ℝ) • (u.1 - a.1))‖ ^ 2 : ℂ) =
        2 * (‖v.1‖ ^ 2 : ℂ) + (‖u.1 - a.1‖ ^ 2 : ℂ) / 2 := by exact_mod_cast h1
    have h2c : (‖v.2 + (1 / 2 : ℝ) • (u.2 - a.2)‖ ^ 2 +
        ‖u.2 - a.2 - (v.2 + (1 / 2 : ℝ) • (u.2 - a.2))‖ ^ 2 : ℂ) =
        2 * (‖v.2‖ ^ 2 : ℂ) + (‖u.2 - a.2‖ ^ 2 : ℂ) / 2 := by exact_mod_cast h2
    push_cast
    linear_combination -(1 / 4 : ℂ) * h1c - (1 / 4 : ℂ) * h2c
  simp_rw [hrewrite]
  rw [integral_const_mul]
  change _ * ∫ v : V × V,
      Complex.exp (-(1 / 2 : ℂ) * (‖v.1‖ ^ 2 : ℂ) +
        (-(Complex.I / 2)) * (⟪u.2 + a.2, v.1⟫_ℝ : ℂ)) *
      Complex.exp (-(1 / 2 : ℂ) * (‖v.2‖ ^ 2 : ℂ) +
        (Complex.I / 2) * (⟪u.1 + a.1, v.2⟫_ℝ : ℂ)) ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod_mul
    (f := fun x : V => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ) +
      (-(Complex.I / 2)) * (⟪u.2 + a.2, x⟫_ℝ : ℂ)))
    (g := fun y : V => Complex.exp (-(1 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ) +
      (Complex.I / 2) * (⟪u.1 + a.1, y⟫_ℝ : ℂ)))]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (1 / 2 : ℂ)) (by norm_num)
      (-(Complex.I / 2)) (u.2 + a.2),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (1 / 2 : ℂ)) (by norm_num)
      (Complex.I / 2) (u.1 + a.1)]
  have hpi : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, ← Complex.cpow_add _ _ (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne')]
    have hadd : (n / 2 : ℂ) + (n / 2 : ℂ) = (n : ℂ) := by ring
    rw [hadd, Complex.cpow_natCast, Complex.ofReal_pow]
  have hpar : ∀ (x y : V),
      (‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 : ℝ) = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    rw [norm_sub_sq_real, norm_add_sq_real]; ring
  calc
    Complex.exp (-((‖u.1 - a.1‖ ^ 2 + ‖u.2 - a.2‖ ^ 2 : ℝ) : ℂ) / 8) *
        ((((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ) *
          Complex.exp ((-(Complex.I / 2)) ^ 2 * (‖u.2 + a.2‖ ^ 2 : ℂ) / (4 * (1 / 2)))) *
        (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ) *
          Complex.exp ((Complex.I / 2) ^ 2 * (‖u.1 + a.1‖ ^ 2 : ℂ) / (4 * (1 / 2)))))
      = (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ) *
          ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (n / 2 : ℂ)) *
        (Complex.exp (-((‖u.1 - a.1‖ ^ 2 + ‖u.2 - a.2‖ ^ 2 : ℝ) : ℂ) / 8) *
          Complex.exp ((-(Complex.I / 2)) ^ 2 * (‖u.2 + a.2‖ ^ 2 : ℂ) / (4 * (1 / 2))) *
          Complex.exp ((Complex.I / 2) ^ 2 * (‖u.1 + a.1‖ ^ 2 : ℂ) / (4 * (1 / 2)))) := by ring
    _ = (((2 * Real.pi) ^ n : ℝ) : ℂ) *
        Complex.exp (-((‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 : ℝ) : ℂ) / 4) *
        (phaseGauss u : ℂ) := by
        rw [hpi]
        unfold phaseGauss
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          mul_assoc, ← Complex.exp_add]
        congr 2
        have h1 : (‖u.1 - a.1‖ ^ 2 + ‖u.1 + a.1‖ ^ 2 : ℂ) =
            2 * (‖u.1‖ ^ 2 : ℂ) + 2 * (‖a.1‖ ^ 2 : ℂ) := by exact_mod_cast hpar u.1 a.1
        have h2 : (‖u.2 - a.2‖ ^ 2 + ‖u.2 + a.2‖ ^ 2 : ℂ) =
            2 * (‖u.2‖ ^ 2 : ℂ) + 2 * (‖a.2‖ ^ 2 : ℂ) := by exact_mod_cast hpar u.2 a.2
        have hi : (Complex.I / 2 : ℂ) ^ 2 = -(1 / 4 : ℂ) := by
          rw [div_pow, Complex.I_sq]; norm_num
        have hni : (-(Complex.I / 2) : ℂ) ^ 2 = -(1 / 4 : ℂ) := by
          rw [neg_sq, hi]
        rw [hi, hni]
        push_cast
        linear_combination -(1 / 8 : ℂ) * h1 - (1 / 8 : ℂ) * h2

/-- Master Gaussian twisted-convolution identity:
`P_W W(a) P_W = e^{-(‖a.1‖² + ‖a.2‖²)/4} P_W`. -/
theorem vacuumProj_comp_op_comp_vacuumProj (W : WeylSystem V H) (a : V × V) :
    vacuumProj W ∘L W.op a ∘L vacuumProj W =
      Complex.exp (-((‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 : ℝ) : ℂ) / 4) • vacuumProj W := by
  set n := Module.finrank ℝ V
  set c : ℝ := (2 * Real.pi)⁻¹ ^ n
  ext ψ : 1
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  have hprod_int : Integrable (fun zw : (V × V) × (V × V) =>
      ((phaseGauss zw.1 * phaseGauss zw.2 : ℝ) : ℂ) •
        (W.op zw.1 (W.op a (W.op zw.2 ψ)))) (volume.prod volume) := by
    have hcont : Continuous fun zw : (V × V) × (V × V) =>
        ((phaseGauss zw.1 * phaseGauss zw.2 : ℝ) : ℂ) •
          (W.op zw.1 (W.op a (W.op zw.2 ψ))) := by
      refine (Complex.continuous_ofReal.comp
        ((continuous_phaseGauss.comp continuous_fst).mul
          (continuous_phaseGauss.comp continuous_snd))).smul ?_
      rw [continuous_iff_continuousAt]
      intro zw₀
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ zw : (V × V) × (V × V),
          ‖W.op zw.1 (W.op a (W.op zw.2 ψ)) - W.op zw₀.1 (W.op a (W.op zw₀.2 ψ))‖ ≤
          ‖W.op zw.2 ψ - W.op zw₀.2 ψ‖ +
          ‖W.op zw.1 (W.op a (W.op zw₀.2 ψ)) - W.op zw₀.1 (W.op a (W.op zw₀.2 ψ))‖ := fun zw => by
        calc
          _ = ‖(W.op zw.1 (W.op a (W.op zw.2 ψ)) - W.op zw.1 (W.op a (W.op zw₀.2 ψ))) +
                (W.op zw.1 (W.op a (W.op zw₀.2 ψ)) - W.op zw₀.1 (W.op a (W.op zw₀.2 ψ)))‖ := by
              congr 1; abel
          _ ≤ ‖W.op zw.1 (W.op a (W.op zw.2 ψ)) - W.op zw.1 (W.op a (W.op zw₀.2 ψ))‖ +
                ‖W.op zw.1 (W.op a (W.op zw₀.2 ψ)) - W.op zw₀.1 (W.op a (W.op zw₀.2 ψ))‖ :=
              norm_add_le _ _
          _ = _ := by rw [← map_sub, W.norm_op_apply, ← map_sub, W.norm_op_apply]
      refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
      have ha1 := tendsto_iff_norm_sub_tendsto_zero.mp
        (((W.strongCont ψ).comp continuous_snd).continuousAt.tendsto (x := zw₀))
      have ha2 := tendsto_iff_norm_sub_tendsto_zero.mp
        (((W.strongCont (W.op a (W.op zw₀.2 ψ))).comp continuous_fst).continuousAt.tendsto
          (x := zw₀))
      simpa using ha1.add ha2
    refine ((integrable_phaseGauss.mul_prod integrable_phaseGauss).mul_const ‖ψ‖).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with zw
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (phaseGauss_pos _).le (phaseGauss_pos _).le),
      W.norm_op_apply, W.norm_op_apply, W.norm_op_apply]
  have hstep1 : vacuumProj W (W.op a (vacuumProj W ψ)) =
      ((c * c : ℝ) : ℂ) • ∫ z : V × V, ∫ u : V × V,
        ((phaseGauss z * phaseGauss (u - a - z) : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I / 2) *
            ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)) • W.op u ψ) := by
    have hpull : ∫ z : V × V, (phaseGauss z : ℂ) • W.op z
          ((c : ℂ) • W.op a (∫ w, (phaseGauss w : ℂ) • W.op w ψ)) =
        (c : ℂ) • ∫ z : V × V, (phaseGauss z : ℂ) •
          W.op z (W.op a (∫ w, (phaseGauss w : ℂ) • W.op w ψ)) := by
      rw [← integral_smul]
      congr 1 with z
      rw [map_smul, smul_comm]
    rw [vacuumProj_apply W (W.op a (vacuumProj W ψ)), vacuumProj_apply W ψ, map_smul]
    change (c : ℂ) • ∫ z : V × V, (phaseGauss z : ℂ) •
        W.op z ((c : ℂ) • W.op a (∫ w, (phaseGauss w : ℂ) • W.op w ψ)) = _
    rw [hpull, smul_smul, ← Complex.ofReal_mul]
    congr 1
    congr 1 with z
    have hcomm := ((W.op z).comp (W.op a)).integral_comp_comm (integrable_vacuumIntegrand W ψ)
    rw [show W.op z (W.op a (∫ w, (phaseGauss w : ℂ) • W.op w ψ)) =
        ∫ w, (phaseGauss w : ℂ) • W.op z (W.op a (W.op w ψ)) from by
      simpa [ContinuousLinearMap.comp_apply, map_smul] using hcomm.symm]
    rw [← integral_smul]
    have hchg' : ∫ w : V × V, (phaseGauss z : ℂ) • ((phaseGauss w : ℂ) •
        W.op z (W.op a (W.op w ψ))) =
      ∫ u : V × V, ((phaseGauss z * phaseGauss (u - a - z) : ℝ) : ℂ) •
        (Complex.exp (-(Complex.I / 2) *
          ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)) • W.op u ψ) := by
      have heq_f : ∀ w : V × V,
          (phaseGauss z : ℂ) • ((phaseGauss w : ℂ) • W.op z (W.op a (W.op w ψ))) =
          ((phaseGauss z * phaseGauss ((w + (z + a)) - a - z) : ℝ) : ℂ) •
            (Complex.exp (-(Complex.I / 2) *
              ((sympForm z ((w + (z + a)) + a) + sympForm a (w + (z + a)) : ℝ) : ℂ)) •
              W.op (w + (z + a)) ψ) := by
        intro w
        rw [smul_smul, ← Complex.ofReal_mul]
        have hw : w + (z + a) - a - z = w := by abel
        rw [hw]
        congr 1
        rw [W.op_apply_ccr, W.op_apply_ccr, smul_smul, ← Complex.exp_add]
        have hsum : (z + a) + w = w + (z + a) := by abel
        rw [hsum]
        congr 2
        have hsymp : sympForm z a + sympForm (z + a) w =
            sympForm z (w + (z + a) + a) + sympForm a (w + (z + a)) := by
          simp only [sympForm_add_left, sympForm_add_right, sympForm_self, zero_add, add_zero]
          have hs : sympForm a z = -sympForm z a := sympForm_skew a z
          linarith
        push_cast [← hsymp]; ring
      simp_rw [heq_f]
      have hadd_inv : (volume : Measure (V × V)).IsAddRightInvariant := by
        change (Measure.prod (volume : Measure V) (volume : Measure V)).IsAddRightInvariant
        infer_instance
      exact integral_add_right_eq_self (μ := (volume : Measure (V × V)))
        (fun u : V × V => ((phaseGauss z * phaseGauss (u - a - z) : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I / 2) *
            ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)) • W.op u ψ)) (z + a)
    exact hchg'
  have hzu_int : Integrable (fun zu : (V × V) × (V × V) =>
      ((phaseGauss zu.1 * phaseGauss (zu.2 - a - zu.1) : ℝ) : ℂ) •
        (Complex.exp (-(Complex.I / 2) *
          ((sympForm zu.1 (zu.2 + a) + sympForm a zu.2 : ℝ) : ℂ)) • W.op zu.2 ψ))
      (volume.prod volume) := by
    have hcont : Continuous fun zu : (V × V) × (V × V) =>
        ((phaseGauss zu.1 * phaseGauss (zu.2 - a - zu.1) : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I / 2) *
            ((sympForm zu.1 (zu.2 + a) + sympForm a zu.2 : ℝ) : ℂ)) • W.op zu.2 ψ) := by
      refine (Complex.continuous_ofReal.comp
        ((continuous_phaseGauss.comp continuous_fst).mul
          (continuous_phaseGauss.comp ((continuous_snd.sub continuous_const).sub
            continuous_fst)))).smul ?_
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ?_))).smul ((W.strongCont ψ).comp continuous_snd)
      unfold sympForm; fun_prop
    have hdom : Integrable (fun zu : (V × V) × (V × V) =>
        phaseGauss zu.1 * phaseGauss (zu.2 - a - zu.1) * ‖ψ‖) (volume.prod volume) := by
      have hadd_inv : (volume : Measure (V × V)).IsAddRightInvariant := by
        change (Measure.prod (volume : Measure V) (volume : Measure V)).IsAddRightInvariant
        infer_instance
      rw [integrable_prod_iff (by unfold phaseGauss; fun_prop)]
      refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
      · have h1 := (integrable_phaseGauss.comp_sub_right (a + z)).const_mul (phaseGauss z)
        exact (h1.mul_const ‖ψ‖).congr (Eventually.of_forall fun u => by
          dsimp only; congr 2; congr 1; abel)
      have heq : (fun z : V × V => ∫ u : V × V,
          ‖phaseGauss z * phaseGauss (u - a - z) * ‖ψ‖‖) =
          fun z : V × V => phaseGauss z * ((4 * Real.pi) ^ n * ‖ψ‖) := by
        ext z
        simp_rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (phaseGauss_pos _).le
          (phaseGauss_pos _).le) (norm_nonneg _)), mul_assoc, integral_const_mul,
          integral_mul_const]
        congr 2
        rw [show (fun u : V × V => phaseGauss (u - a - z)) =
          fun u => phaseGauss (u - (a + z)) by ext u; simp [sub_sub],
          integral_sub_right_eq_self, integral_phaseGauss]
      rw [heq]
      exact integrable_phaseGauss.mul_const _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with zu
    rw [norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (phaseGauss_pos _).le (phaseGauss_pos _).le),
      show ‖Complex.exp (-(Complex.I / 2) *
        ((sympForm zu.1 (zu.2 + a) + sympForm a zu.2 : ℝ) : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp,
      one_mul, W.norm_op_apply]
  rw [hstep1, integral_integral_swap hzu_int]
  have hinner_u : ∀ u : V × V,
      ∫ z : V × V, ((phaseGauss z * phaseGauss (u - a - z) : ℝ) : ℂ) •
        (Complex.exp (-(Complex.I / 2) *
          ((sympForm z (u + a) + sympForm a u : ℝ) : ℂ)) • W.op u ψ) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) •
        (Complex.exp (-((‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 : ℝ) : ℂ) / 4) •
          ((phaseGauss u : ℂ) • W.op u ψ)) := by
    intro u
    simp_rw [smul_smul, Complex.ofReal_mul]
    rw [integral_smul_const, integral_twisted_phaseGauss_ccr a u]
    simp only [mul_assoc]
    rfl
  simp_rw [hinner_u]
  rw [integral_smul, integral_smul, vacuumProj_apply]
  simp only [smul_smul]
  have hcoeff : ((c * c : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp only [c]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_pow, mul_one]
  rw [← mul_assoc, hcoeff, mul_comm]

/-- `P_W` is idempotent: `P_W² = P_W`. -/
theorem vacuumProj_idem (W : WeylSystem V H) : vacuumProj W ∘L vacuumProj W = vacuumProj W := by
  have h := vacuumProj_comp_op_comp_vacuumProj W 0
  rw [W.op_zero] at h
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, norm_zero,
    Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, one_smul] at h
  exact h

/-- Non-vanishing: on every nontrivial Hilbert space, `P_W ≠ 0` (by iterated Fourier inversion). -/
theorem vacuumProj_ne_zero [Nontrivial H] (W : WeylSystem V H) : vacuumProj W ≠ 0 := by
  intro hzero
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  have hvanish : ∀ b : V × V,
      ∫ z : V × V, Complex.exp (Complex.I * (sympForm b z : ℂ)) *
        ((phaseGauss z : ℂ) * ⟪ψ, W.op z ψ⟫_ℂ) = 0 := by
    intro b
    have h0 : ⟪W.op b ψ, vacuumProj W (W.op b ψ)⟫_ℂ = 0 := by simp [hzero]
    rw [inner_vacuumProj_right] at h0
    have hpos : (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi)⁻¹ ^ Module.finrank ℝ V ≠ 0)
    have h0' := (mul_eq_zero.mp h0).resolve_left hpos
    convert h0' using 1
    congr 1 with z
    rw [W.inner_op_left, W.op_conj_phase, inner_smul_right]
    ring
  let f (z : V × V) : ℂ := (phaseGauss z : ℂ) * ⟪ψ, W.op z ψ⟫_ℂ
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_phaseGauss).mul
      (continuous_const.inner (W.strongCont ψ))
  have hf_int : Integrable f volume := by
    refine (integrable_phaseGauss.mul_const (‖ψ‖ * ‖ψ‖)).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phaseGauss_pos z).le]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm ψ (W.op z ψ)).trans (by rw [W.norm_op_apply])) (phaseGauss_pos z).le
  have hf_zero : ∀ z : V × V, f z = 0 := by
    -- Iterated Fourier inversion on `V`: first fix `p` and take `𝓕` in `q`, then `𝓕` in `p`.
    have hstep : ∀ q p : V, ∫ z₁ : V, Complex.exp (-Complex.I * ⟪z₁, p⟫_ℝ) *
        (∫ z₂ : V, Complex.exp (Complex.I * ⟪z₂, q⟫_ℝ) * f (z₁, z₂)) = 0 := by
      intro q p
      have hv := hvanish (q, p)
      have hint_z : Integrable (fun z : V × V =>
          Complex.exp (Complex.I * (sympForm (q, p) z : ℂ)) * f z) (volume.prod volume) := by
        refine hf_int.norm.mono' ?_ ?_
        · exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (by unfold sympForm; fun_prop)))).aestronglyMeasurable.mul
            hf_cont.aestronglyMeasurable
        · filter_upwards with z
          rw [norm_mul, show ‖Complex.exp (Complex.I * (sympForm (q, p) z : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp, one_mul]
      have hswap : ∫ z₁ : V, Complex.exp (-Complex.I * ⟪z₁, p⟫_ℝ) *
          (∫ z₂ : V, Complex.exp (Complex.I * ⟪z₂, q⟫_ℝ) * f (z₁, z₂)) =
        ∫ z : V × V, Complex.exp (Complex.I * (sympForm (q, p) z : ℂ)) * f z := by
        change ∫ z₁ : V, _ = ∫ z : V × V, _ ∂(volume.prod volume)
        rw [MeasureTheory.integral_prod _ hint_z]
        congr 1 with z₁
        rw [← integral_const_mul]
        congr 1 with z₂
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; unfold sympForm; simp [real_inner_comm]; ring
      rw [hswap]; exact hv
    have hg_zero : ∀ (q : V) (z₁ : V),
        ∫ z₂ : V, Complex.exp (Complex.I * ⟪z₂, q⟫_ℝ) * f (z₁, z₂) = 0 := by
      intro q
      let g (z₁ : V) : ℂ := ∫ z₂ : V, Complex.exp (Complex.I * ⟪z₂, q⟫_ℝ) * f (z₁, z₂)
      have h1_int : Integrable (fun x : V => Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume := by
        have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := V) (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
        refine hc.norm.congr (Eventually.of_forall fun x => ?_)
        simp [Complex.norm_exp, ← Complex.ofReal_pow]
      have hg_int : Integrable g volume := by
        have hdom : Integrable (fun z : V × V => phaseGauss z * (‖ψ‖ * ‖ψ‖)) (volume.prod volume) :=
          integrable_phaseGauss.mul_const _
        have hprod_f : Integrable (fun z : V × V =>
            Complex.exp (Complex.I * ⟪z.2, q⟫_ℝ) * f z) (volume.prod volume) := by
          refine hdom.mono' ?_ ?_
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp
                (continuous_snd.inner continuous_const)))).aestronglyMeasurable.mul
              hf_cont.aestronglyMeasurable
          · filter_upwards with z
            rw [norm_mul, show ‖Complex.exp (Complex.I * (⟪z.2, q⟫_ℝ : ℂ))‖ = 1 by
              rw [Complex.norm_exp]; simp, one_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (phaseGauss_pos z).le]
            exact mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm ψ (W.op z ψ)).trans (by rw [W.norm_op_apply]))
              (phaseGauss_pos z).le
        exact hprod_f.integral_prod_left
      have hg_cont : Continuous g := by
        apply continuous_of_dominated (bound := fun z₂ : V =>
          Real.exp (-(‖z₂‖ ^ 2) / 4) * (‖ψ‖ * ‖ψ‖))
        · intro z₁
          exact ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const)))).mul
            (hf_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        · intro z₁; filter_upwards with z₂
          rw [norm_mul, show ‖Complex.exp (Complex.I * (⟪z₂, q⟫_ℝ : ℂ))‖ = 1 by
            rw [Complex.norm_exp]; simp, one_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (phaseGauss_pos _).le]
          have hle : phaseGauss (z₁, z₂) ≤ Real.exp (-(‖z₂‖ ^ 2) / 4) := by
            unfold phaseGauss; gcongr; nlinarith [sq_nonneg ‖z₁‖]
          calc
            phaseGauss (z₁, z₂) * ‖⟪ψ, W.op (z₁, z₂) ψ⟫_ℂ‖
              ≤ phaseGauss (z₁, z₂) * (‖ψ‖ * ‖ψ‖) :=
                mul_le_mul_of_nonneg_left
                  ((norm_inner_le_norm ψ (W.op (z₁, z₂) ψ)).trans (by rw [W.norm_op_apply]))
                  (phaseGauss_pos _).le
            _ ≤ Real.exp (-(‖z₂‖ ^ 2) / 4) * (‖ψ‖ * ‖ψ‖) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
        · exact (h1_int.congr (Eventually.of_forall fun z₂ => by ring_nf)).mul_const _
        · filter_upwards with z₂; fun_prop
      have hFg_zero : 𝓕 g = 0 := by
        ext w
        rw [Real.fourier_eq']
        have h := hstep q ((2 * Real.pi) • w)
        convert h using 1
        congr 1 with z₁
        rw [smul_eq_mul]
        dsimp only [g]
        congr 2; rw [inner_smul_right]; push_cast; ring
      have hinv := hg_cont.fourierInv_fourier_eq hg_int
        (by rw [hFg_zero]; exact integrable_zero _ _ _)
      rw [hFg_zero] at hinv
      intro z₁
      simpa [Real.fourierInv_eq'] using (congrFun hinv z₁).symm
    intro ⟨z₁, z₂⟩
    have hf1_cont : Continuous fun y : V => f (z₁, y) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    have hf1_int : Integrable (fun y : V => f (z₁, y)) volume := by
      have hdom : Integrable (fun y : V => Real.exp (-(‖y‖ ^ 2) / 4) * (‖ψ‖ * ‖ψ‖)) volume := by
        have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := V) (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : V)
        exact (hc.norm.congr (Eventually.of_forall fun y => by
          simp [Complex.norm_exp, ← Complex.ofReal_pow]; ring_nf)).mul_const _
      refine hdom.mono' hf1_cont.aestronglyMeasurable ?_
      filter_upwards with y
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phaseGauss_pos _).le]
      have hle : phaseGauss (z₁, y) ≤ Real.exp (-(‖y‖ ^ 2) / 4) := by
        unfold phaseGauss; gcongr; nlinarith [sq_nonneg ‖z₁‖]
      calc
        phaseGauss (z₁, y) * ‖⟪ψ, W.op (z₁, y) ψ⟫_ℂ‖
          ≤ phaseGauss (z₁, y) * (‖ψ‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm ψ (W.op (z₁, y) ψ)).trans (by rw [W.norm_op_apply]))
              (phaseGauss_pos _).le
        _ ≤ Real.exp (-(‖y‖ ^ 2) / 4) * (‖ψ‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    have hFf_zero : 𝓕 (fun y : V => f (z₁, y)) = 0 := by
      ext w
      rw [Real.fourier_eq']
      have h := hg_zero (-(2 * Real.pi) • w) z₁
      convert h using 1
      congr 1 with y
      rw [smul_eq_mul]
      congr 2; rw [inner_smul_right]; push_cast; ring
    have hinv := hf1_cont.fourierInv_fourier_eq hf1_int
      (by rw [hFf_zero]; exact integrable_zero _ _ _)
    rw [hFf_zero] at hinv
    simpa [Real.fourierInv_eq'] using (congrFun hinv z₂).symm
  have h0 : (phaseGauss (0 : V × V) : ℂ) * ⟪ψ, W.op 0 ψ⟫_ℂ = 0 := hf_zero 0
  rw [show phaseGauss (0 : V × V) = 1 by simp [phaseGauss], Complex.ofReal_one, one_mul,
    W.op_zero, one_apply_eq_self, inner_self_eq_zero] at h0
  exact hψ h0

end VacuumProjection

/-! ### Schrödinger vacuum projection, irreducibility, and Schur's lemma -/

section SchrodingerIrreducible

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For the Schrödinger Weyl system, `P_{W_Schr} g₀ = g₀`. -/
theorem vacuumProj_schrodingerWeyl_gaussGround :
    vacuumProj (schrodingerWeyl V) (gaussGround V) = gaussGround V := by
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  set n := Module.finrank ℝ V
  have hinner : ∀ z : V × V,
      ⟪(schrodingerWeyl V).op z (gaussGround V),
        vacuumProj (schrodingerWeyl V) (gaussGround V)⟫_ℂ =
      ⟪(schrodingerWeyl V).op z (gaussGround V), gaussGround V⟫_ℂ := by
    intro z
    rw [inner_vacuumProj_right]
    have hlhs : ∫ w : V × V, (phaseGauss w : ℂ) *
        ⟪(schrodingerWeyl V).op z (gaussGround V),
          (schrodingerWeyl V).op w (gaussGround V)⟫_ℂ =
        (((2 * Real.pi) ^ n : ℝ) : ℂ) *
          Complex.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
      have hcongr : ∀ w : V × V,
          (phaseGauss w : ℂ) *
            ⟪(schrodingerWeyl V).op z (gaussGround V),
              (schrodingerWeyl V).op w (gaussGround V)⟫_ℂ =
          (phaseGauss w : ℂ) *
            Complex.exp ((Complex.I / 2) * (sympForm z w : ℂ)) *
            Complex.exp (-((‖w.1 - z.1‖ ^ 2 + ‖w.2 - z.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
        intro w
        rw [(schrodingerWeyl V).inner_op_op, inner_gaussGround_schrodingerOp]
        simp only [Prod.fst_sub, Prod.snd_sub, mul_assoc]
      simp_rw [hcongr]
      have hsh := congrArg (starRingEnd ℂ) (integral_twisted_phaseGauss_ccr (V := V) (-z) 0)
      have hconj := (Complex.conjCLE.integral_comp_comm
        (μ := (volume : Measure (V × V)))
        (φ := fun w : V × V =>
          (phaseGauss w : ℂ) * (phaseGauss (0 - (-z) - w) : ℂ) *
            Complex.exp (-(Complex.I / 2) *
              ((sympForm w (0 + (-z)) + sympForm (-z) 0 : ℝ) : ℂ)))).symm
      change (starRingEnd ℂ) (∫ w : V × V, _) = _ at hsh
      rw [show (starRingEnd ℂ) (∫ w : V × V,
          (phaseGauss w : ℂ) * (phaseGauss (0 - (-z) - w) : ℂ) *
            Complex.exp (-(Complex.I / 2) *
              ((sympForm w (0 + (-z)) + sympForm (-z) 0 : ℝ) : ℂ))) =
        ∫ w : V × V, (starRingEnd ℂ)
          ((phaseGauss w : ℂ) * (phaseGauss (0 - (-z) - w) : ℂ) *
            Complex.exp (-(Complex.I / 2) *
              ((sympForm w (0 + (-z)) + sympForm (-z) 0 : ℝ) : ℂ))) from hconj] at hsh
      have heq_int : ∫ w : V × V,
          (phaseGauss w : ℂ) *
            Complex.exp ((Complex.I / 2) * (sympForm z w : ℂ)) *
            Complex.exp (-((‖w.1 - z.1‖ ^ 2 + ‖w.2 - z.2‖ ^ 2 : ℝ) : ℂ) / 4) =
          ∫ w : V × V, (starRingEnd ℂ)
            ((phaseGauss w : ℂ) * (phaseGauss (0 - (-z) - w) : ℂ) *
              Complex.exp (-(Complex.I / 2) *
                ((sympForm w (0 + (-z)) + sympForm (-z) 0 : ℝ) : ℂ))) := by
        congr 1 with w
        rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
        rw [zero_sub, neg_neg, zero_add, sympForm_zero_right, add_zero, sympForm_neg_right,
          sympForm_skew w z]
        have hpg : (phaseGauss (z - w) : ℂ) =
            Complex.exp (-((‖w.1 - z.1‖ ^ 2 + ‖w.2 - z.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
          unfold phaseGauss
          rw [Complex.ofReal_exp]
          congr 1
          have h1 : ‖(z - w).1‖ = ‖w.1 - z.1‖ := by
            change ‖z.1 - w.1‖ = ‖w.1 - z.1‖; exact norm_sub_rev z.1 w.1
          have h2 : ‖(z - w).2‖ = ‖w.2 - z.2‖ := by
            change ‖z.2 - w.2‖ = ‖w.2 - z.2‖; exact norm_sub_rev z.2 w.2
          rw [h1, h2]; push_cast; ring
        rw [hpg]
        have hph : (starRingEnd ℂ) (-(Complex.I / 2) * ((- -sympForm z w : ℝ) : ℂ)) =
            (Complex.I / 2) * (sympForm z w : ℂ) := by
          simp [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hph]; ring
      rw [heq_int, hsh]
      rw [show phaseGauss (0 : V × V) = 1 by simp [phaseGauss], Complex.ofReal_one, mul_one,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_ofNat, n]
    rw [hlhs, ← mul_assoc]
    have hcancel : (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ h2pi.ne', one_pow, Complex.ofReal_one]
    rw [hcancel, one_mul]
    rw [show ⟪(schrodingerWeyl V).op z (gaussGround V), gaussGround V⟫_ℂ =
        star ⟪gaussGround V, (schrodingerWeyl V).op z (gaussGround V)⟫_ℂ from
        (inner_conj_symm _ _).symm,
      inner_gaussGround_schrodingerOp, Complex.star_def, ← Complex.exp_conj]
    simp [map_ofNat]
  have hcl : vacuumProj (schrodingerWeyl V) (gaussGround V) - gaussGround V ∈
      ((schrodingerWeyl V).cyclicSubspace (gaussGround V))ᗮ := by
    have hsub : Submodule.span ℂ (Set.range fun z : V × V =>
        (schrodingerWeyl V).op z (gaussGround V)) ≤
        (Submodule.span ℂ {vacuumProj (schrodingerWeyl V) (gaussGround V) - gaussGround V})ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, rfl⟩
      change (schrodingerWeyl V).op z (gaussGround V) ∈
        (Submodule.span ℂ {vacuumProj (schrodingerWeyl V) (gaussGround V) - gaussGround V})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_right, hinner z, sub_self]
    have hcl_sub := Submodule.topologicalClosure_minimal
      (s := Submodule.span ℂ (Set.range fun z : V × V =>
        (schrodingerWeyl V).op z (gaussGround V)))
      hsub (Submodule.isClosed_orthogonal _)
    intro u hu
    have := hcl_sub hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    exact this
  rw [dense_span_schrodingerWeyl_gaussGround, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at hcl
  exact sub_eq_zero.mp hcl

/-- `P_{W_Schr}` is the rank-one orthogonal projection onto `ℂ · g₀`. -/
theorem vacuumProj_schrodingerWeyl_eq_rankOne (ψ : L2 V) :
    vacuumProj (schrodingerWeyl V) ψ = ⟪gaussGround V, ψ⟫_ℂ • gaussGround V := by
  let rankOne : L2 V →L[ℂ] L2 V :=
    (innerSL ℂ (gaussGround V)).smulRight (gaussGround V)
  have heq : vacuumProj (schrodingerWeyl V) = rankOne := by
    have hsub : ∀ z : V × V,
        vacuumProj (schrodingerWeyl V) ((schrodingerWeyl V).op z (gaussGround V)) =
        rankOne ((schrodingerWeyl V).op z (gaussGround V)) := by
      intro z
      calc
        vacuumProj (schrodingerWeyl V) ((schrodingerWeyl V).op z (gaussGround V))
          = (vacuumProj (schrodingerWeyl V) ∘L (schrodingerWeyl V).op z ∘L
              vacuumProj (schrodingerWeyl V)) (gaussGround V) := by
            simp [vacuumProj_schrodingerWeyl_gaussGround]
        _ = Complex.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) / 4) •
              vacuumProj (schrodingerWeyl V) (gaussGround V) := by
            rw [vacuumProj_comp_op_comp_vacuumProj]; rfl
        _ = ⟪gaussGround V, (schrodingerWeyl V).op z (gaussGround V)⟫_ℂ • gaussGround V := by
            rw [vacuumProj_schrodingerWeyl_gaussGround, inner_gaussGround_schrodingerOp]
    have hmem : ∀ u ∈ (schrodingerWeyl V).cyclicSubspace (gaussGround V),
        vacuumProj (schrodingerWeyl V) u = rankOne u := by
      have hsp : Submodule.span ℂ (Set.range fun z : V × V =>
          (schrodingerWeyl V).op z (gaussGround V)) ≤
          LinearMap.eqLocus (vacuumProj (schrodingerWeyl V)).toLinearMap rankOne.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨z, rfl⟩
        exact hsub z
      have hcl : IsClosed (LinearMap.eqLocus (vacuumProj (schrodingerWeyl V)).toLinearMap
          rankOne.toLinearMap : Set (L2 V)) :=
        isClosed_eq (vacuumProj (schrodingerWeyl V)).continuous rankOne.continuous
      exact fun u hu => Submodule.topologicalClosure_minimal
        (s := Submodule.span ℂ (Set.range fun z : V × V =>
          (schrodingerWeyl V).op z (gaussGround V))) hsp hcl hu
    ext u : 1
    exact hmem u (by rw [dense_span_schrodingerWeyl_gaussGround]; exact Submodule.mem_top)
  exact congrArg (fun T : L2 V →L[ℂ] L2 V => T ψ) heq

/-- Restrict a Weyl system `W` to a closed `W`-invariant subspace `K`. -/
def WeylSystem.restrict {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (W : WeylSystem V H') (K : Submodule ℂ H')
    (_hK_closed : IsClosed (K : Set H'))
    (hK_inv : ∀ z : V × V, ∀ x ∈ K, W.op z x ∈ K)
    [CompleteSpace K] :
    WeylSystem V K :=
  let restrictOp (z : V × V) : K →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨W.op z x.1, hK_inv z x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
      1 (fun x => by change ‖W.op z x.1‖ ≤ 1 * ‖x.1‖; rw [W.norm_op_apply, one_mul])
  { op := restrictOp
    isUnitary := fun z => by
      have hadj : ∀ (w : V × V) (x y : K), ⟪restrictOp w x, y⟫_ℂ = ⟪x, restrictOp (-w) y⟫_ℂ :=
        fun w x y => W.inner_op_left w x.1 y.1
      have hsub_adj : (restrictOp z).adjoint = restrictOp (-z) := by
        symm
        exact (ContinuousLinearMap.eq_adjoint_iff (restrictOp (-z)) (restrictOp z)).mpr
          fun x y => by
            have := hadj (-z) x y
            rw [neg_neg] at this
            exact this
      rw [hsub_adj]
      constructor
      · ext x : 1; apply Subtype.ext
        change W.op (-z) (W.op z x.1) = x.1
        rw [W.op_apply_ccr, sympForm_neg_left, sympForm_self, neg_zero, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, one_smul, neg_add_cancel, W.op_zero]
        rfl
      · ext x : 1; apply Subtype.ext
        change W.op z (W.op (-z) x.1) = x.1
        rw [W.op_apply_ccr, sympForm_neg_right, sympForm_self, neg_zero, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, one_smul, add_neg_cancel, W.op_zero]
        rfl
    strongCont := fun x => Continuous.subtype_mk (W.strongCont x.1) _
    ccr := fun z₁ z₂ => by
      ext x : 1; apply Subtype.ext
      exact W.op_apply_ccr z₁ z₂ x.1 }

/-- `vacuumProj` commutes with inclusion of a closed `W`-invariant subspace. -/
theorem vacuumProj_restrict_coe {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (W : WeylSystem V H') (K : Submodule ℂ H')
    (hK_closed : IsClosed (K : Set H'))
    (hK_inv : ∀ z : V × V, ∀ x ∈ K, W.op z x ∈ K)
    [CompleteSpace K] (x : K) :
    ((vacuumProj (W.restrict K hK_closed hK_inv) x : K) : H') = vacuumProj W x.1 := by
  rw [vacuumProj_apply, vacuumProj_apply]
  change (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) •
      (K.subtypeL (∫ z : V × V, (phaseGauss z : ℂ) • (W.restrict K hK_closed hK_inv).op z x)) = _
  have h := K.subtypeL.integral_comp_comm
    (integrable_vacuumIntegrand (W.restrict K hK_closed hK_inv) x)
  rw [← h]
  rfl

/-- The Schrödinger Weyl system is irreducible. -/
theorem schrodingerWeyl_isIrreducible : (schrodingerWeyl V).IsIrreducible := by
  intro K hK_closed hK_inv
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  right
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : Nontrivial K := by
    have hne_bot : K ≠ ⊥ := hbot
    rw [Submodule.ne_bot_iff] at hne_bot
    obtain ⟨x, hx, hne⟩ := hne_bot
    exact ⟨⟨x, hx⟩, 0, fun h => hne (congrArg Subtype.val h)⟩
  have hne := vacuumProj_ne_zero ((schrodingerWeyl V).restrict K hK_closed hK_inv)
  have hex : ∃ u : K, vacuumProj ((schrodingerWeyl V).restrict K hK_closed hK_inv) u ≠ 0 := by
    by_contra! hall
    apply hne; apply ContinuousLinearMap.ext; intro u; exact hall u
  obtain ⟨u, hu⟩ := hex
  let v : K := vacuumProj ((schrodingerWeyl V).restrict K hK_closed hK_inv) u
  have hv_mem : (v : L2 V) ∈ K := v.2
  have hv_eq : (v : L2 V) = ⟪gaussGround V, u.1⟫_ℂ • gaussGround V := by
    rw [vacuumProj_restrict_coe, vacuumProj_schrodingerWeyl_eq_rankOne]
  have hc_ne : ⟪gaussGround V, u.1⟫_ℂ ≠ 0 := by
    intro hc0; apply hu; apply Subtype.ext; rw [hv_eq, hc0, zero_smul]; rfl
  have hg_mem : gaussGround V ∈ K := by
    have := K.smul_mem (⟪gaussGround V, u.1⟫_ℂ)⁻¹ hv_mem
    rwa [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at this
  have hcyc : (schrodingerWeyl V).cyclicSubspace (gaussGround V) ≤ K := by
    refine Submodule.topologicalClosure_minimal
      (s := Submodule.span ℂ (Set.range fun z : V × V =>
        (schrodingerWeyl V).op z (gaussGround V))) ?_ hK_closed
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact hK_inv z _ hg_mem
  rw [dense_span_schrodingerWeyl_gaussGround] at hcyc
  exact top_le_iff.mp hcyc

/-- Schur's lemma for the Schrödinger Weyl system: every bounded intertwiner is scalar. -/
theorem schur_schrodingerWeyl (T : L2 V →L[ℂ] L2 V)
    (hT : ∀ z : V × V, T ∘L (schrodingerWeyl V).op z = (schrodingerWeyl V).op z ∘L T) :
    ∃ c : ℂ, T = c • 1 := by
  have hcomm := commute_vacuumProj (schrodingerWeyl V) T hT
  let c : ℂ := ⟪gaussGround V, T (gaussGround V)⟫_ℂ
  refine ⟨c, ?_⟩
  have hTg : T (gaussGround V) = c • gaussGround V := by
    calc
      T (gaussGround V) = T (vacuumProj (schrodingerWeyl V) (gaussGround V)) := by
        rw [vacuumProj_schrodingerWeyl_gaussGround]
      _ = vacuumProj (schrodingerWeyl V) (T (gaussGround V)) :=
        congrArg (fun S : L2 V →L[ℂ] L2 V => S (gaussGround V)) hcomm
      _ = c • gaussGround V := vacuumProj_schrodingerWeyl_eq_rankOne _
  have hsp : Submodule.span ℂ (Set.range fun z : V × V =>
      (schrodingerWeyl V).op z (gaussGround V)) ≤
      LinearMap.eqLocus T.toLinearMap (c • (1 : L2 V →L[ℂ] L2 V)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    change T ((schrodingerWeyl V).op z (gaussGround V)) =
      c • (schrodingerWeyl V).op z (gaussGround V)
    have hz := congrArg (fun S : L2 V →L[ℂ] L2 V => S (gaussGround V)) (hT z)
    change T ((schrodingerWeyl V).op z (gaussGround V)) =
      (schrodingerWeyl V).op z (T (gaussGround V)) at hz
    rw [hz, hTg, map_smul]
  have hcl : IsClosed (LinearMap.eqLocus T.toLinearMap
      (c • (1 : L2 V →L[ℂ] L2 V)).toLinearMap : Set (L2 V)) :=
    isClosed_eq T.continuous (c • (1 : L2 V →L[ℂ] L2 V)).continuous
  ext u : 1
  exact Submodule.topologicalClosure_minimal
    (s := Submodule.span ℂ (Set.range fun z : V × V =>
      (schrodingerWeyl V).op z (gaussGround V))) hsp hcl
    (show u ∈ (schrodingerWeyl V).cyclicSubspace (gaussGround V) by
      rw [dense_span_schrodingerWeyl_gaussGround]; exact Submodule.mem_top)

end SchrodingerIrreducible

/-! ### Cyclic intertwiner, multiplicity decomposition, and Stone–von Neumann uniqueness -/

section StoneVonNeumann

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Key matrix-coefficient identity for any vacuum vector `v ∈ ran(P_W)`. -/
theorem inner_vacuum_op_eq (W : WeylSystem V H) {v₁ v₂ : H}
    (hv₁ : vacuumProj W v₁ = v₁) (hv₂ : vacuumProj W v₂ = v₂) (z₁ z₂ : V × V) :
    ⟪W.op z₁ v₁, W.op z₂ v₂⟫_ℂ =
      ⟪(schrodingerWeyl V).op z₁ (gaussGround V),
        (schrodingerWeyl V).op z₂ (gaussGround V)⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [W.inner_op_op, (schrodingerWeyl V).inner_op_op, inner_gaussGround_schrodingerOp, mul_assoc]
  congr 1
  calc
    ⟪v₁, W.op (z₂ - z₁) v₂⟫_ℂ
      = ⟪vacuumProj W v₁, W.op (z₂ - z₁) (vacuumProj W v₂)⟫_ℂ := by rw [hv₁, hv₂]
    _ = ⟪v₁, (vacuumProj W ∘L W.op (z₂ - z₁) ∘L vacuumProj W) v₂⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, vacuumProj_adjoint]; rfl
    _ = Complex.exp (-((‖(z₂ - z₁).1‖ ^ 2 + ‖(z₂ - z₁).2‖ ^ 2 : ℝ) : ℂ) / 4) *
          ⟪v₁, v₂⟫_ℂ := by
        rw [vacuumProj_comp_op_comp_vacuumProj, smul_apply, hv₂,
          inner_smul_right]

/-- Orthogonal vacuum vectors generate mutually orthogonal cyclic subspaces. -/
theorem cyclicSubspace_orthogonal (W : WeylSystem V H) {v₁ v₂ : H}
    (hv₁ : vacuumProj W v₁ = v₁) (hv₂ : vacuumProj W v₂ = v₂)
    (horth : ⟪v₁, v₂⟫_ℂ = 0) :
    W.cyclicSubspace v₁ ⟂ W.cyclicSubspace v₂ := by
  intro x hx y hy
  have h1 : ∀ z₁ z₂ : V × V, ⟪W.op z₁ v₁, W.op z₂ v₂⟫_ℂ = 0 := fun z₁ z₂ => by
    rw [inner_vacuum_op_eq W hv₁ hv₂, horth, mul_zero]
  have hsp1 : Submodule.span ℂ (Set.range fun z₁ : V × V => W.op z₁ v₁) ≤
      (Submodule.span ℂ (Set.range fun z₂ : V × V => W.op z₂ v₂))ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z₁, rfl⟩
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨z₂, rfl⟩; rw [← inner_conj_symm, h1 z₁ z₂, map_zero]
    · exact inner_zero_left _
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  have hx_orth : x ∈ (Submodule.span ℂ (Set.range fun z₂ : V × V => W.op z₂ v₂))ᗮ :=
    Submodule.topologicalClosure_minimal
      (s := Submodule.span ℂ (Set.range fun z₁ : V × V => W.op z₁ v₁))
      hsp1 (Submodule.isClosed_orthogonal _) hx
  have hsp2 : Submodule.span ℂ (Set.range fun z₂ : V × V => W.op z₂ v₂) ≤
      (Submodule.span ℂ {x})ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z₂, rfl⟩
    change W.op z₂ v₂ ∈ (Submodule.span ℂ {x})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm,
      hx_orth _ (Submodule.subset_span ⟨z₂, rfl⟩), map_zero]
  have hy_orth := Submodule.topologicalClosure_minimal
    (s := Submodule.span ℂ (Set.range fun z₂ : V × V => W.op z₂ v₂))
    hsp2 (Submodule.isClosed_orthogonal _) hy
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy_orth
  rw [← inner_conj_symm, hy_orth, map_zero]

/-- Isometric intertwiner from `L²(V)` onto `W.cyclicSubspace v` for any unit vacuum vector `v`. -/
theorem exists_cyclicIntertwiner (W : WeylSystem V H) {v : H}
    (hvP : vacuumProj W v = v) (hv : ‖v‖ = 1) :
    ∃ U : L2 V ≃ₗᵢ[ℂ] W.cyclicSubspace v,
      ∀ (z : V × V) (ψ : L2 V),
        ((U ((schrodingerWeyl V).op z ψ) : W.cyclicSubspace v) : H) = W.op z (U ψ).1 := by
  have : CompleteSpace (W.cyclicSubspace v) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- Build a linear isometry `Φ : span {W_Schr z g₀} →ₗᵢ[ℂ] H` and extend by density!
  let S : Submodule ℂ (L2 V) :=
    Submodule.span ℂ (Set.range fun z : V × V => (schrodingerWeyl V).op z (gaussGround V))
  have hnorm_fin : ∀ (s : Finset (V × V)) (c : V × V → ℂ),
      ‖∑ z ∈ s, c z • W.op z v‖ =
        ‖∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V)‖ := by
    intro s c
    have hsq : ‖∑ z ∈ s, c z • W.op z v‖ ^ 2 =
        ‖∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V)‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      simp only [Complex.ofReal_pow]
      have h1 : (‖∑ z ∈ s, c z • W.op z v‖ : ℂ) ^ 2 =
          ⟪∑ z ∈ s, c z • W.op z v, ∑ z ∈ s, c z • W.op z v⟫_ℂ := by
        exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ z ∈ s, c z • W.op z v)).symm
      have h2 : (‖∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V)‖ : ℂ) ^ 2 =
          ⟪∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V),
            ∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V)⟫_ℂ := by
        exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V))).symm
      rw [h1, h2]
      simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right]
      congr 1 with z₁; congr 1 with z₂
      rw [inner_vacuum_op_eq W hvP hvP, inner_self_eq_norm_sq_to_K, hv]
      simp
    nlinarith [norm_nonneg (∑ z ∈ s, c z • W.op z v),
      norm_nonneg (∑ z ∈ s, c z • (schrodingerWeyl V).op z (gaussGround V))]
  have hwd : ∀ (f₁ f₂ : (V × V) →₀ ℂ),
      Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V)) f₁ =
      Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V)) f₂ →
      Finsupp.linearCombination ℂ (fun z => W.op z v) f₁ =
      Finsupp.linearCombination ℂ (fun z => W.op z v) f₂ := by
    intro f₁ f₂ heq
    have hsub : Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V))
        (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    have hn : ‖Finsupp.linearCombination ℂ (fun z => W.op z v) (f₁ - f₂)‖ = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, hnorm_fin]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrArg norm hsub
    rw [map_sub] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  -- Construct `Φ₀ : S →ₗᵢ[ℂ] W.cyclicSubspace v` via `LinearMap.lift` / `Classical.choose`.
  let ι := S.subtype
  have hsurj : ∀ u ∈ S, ∃ f : (V × V) →₀ ℂ,
      Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V)) f = u :=
    fun u hu => Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  let toFunS (u : S) : W.cyclicSubspace v :=
    ⟨Finsupp.linearCombination ℂ (fun z => W.op z v) (hsurj u.1 u.2).choose,
      Submodule.le_topologicalClosure _
        (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨_, rfl⟩)⟩
  have htoFunS_spec : ∀ (u : S) (f : (V × V) →₀ ℂ),
      Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V)) f = u.1 →
      (toFunS u : H) = Finsupp.linearCombination ℂ (fun z => W.op z v) f := by
    intro u f hf
    exact hwd _ f ((hsurj u.1 u.2).choose_spec.trans hf.symm)
  let Φ₀ : S →ₗᵢ[ℂ] W.cyclicSubspace v :=
    { toFun := toFunS
      map_add' := fun u₁ u₂ => Subtype.ext <| by
        rw [htoFunS_spec (u₁ + u₂) ((hsurj u₁.1 u₁.2).choose + (hsurj u₂.1 u₂.2).choose)
          (by rw [map_add, (hsurj u₁.1 u₁.2).choose_spec, (hsurj u₂.1 u₂.2).choose_spec]; rfl),
          map_add]
        rfl
      map_smul' := fun c u => Subtype.ext <| by
        rw [htoFunS_spec (c • u) (c • (hsurj u.1 u.2).choose)
          (by rw [map_smul, (hsurj u.1 u.2).choose_spec]; rfl), map_smul]
        rfl
      norm_map' := fun u => by
        change ‖(toFunS u : H)‖ = ‖u.1‖
        have h1 := (hsurj u.1 u.2).choose_spec
        rw [htoFunS_spec u _ h1, Finsupp.linearCombination_apply, Finsupp.sum, hnorm_fin]
        calc ‖∑ z ∈ (hsurj u.1 u.2).choose.support,
              (hsurj u.1 u.2).choose z • (schrodingerWeyl V).op z (gaussGround V)‖
            = ‖Finsupp.linearCombination ℂ (fun z => (schrodingerWeyl V).op z (gaussGround V))
                (hsurj u.1 u.2).choose‖ := by rw [Finsupp.linearCombination_apply, Finsupp.sum]
          _ = ‖u.1‖ := congrArg norm h1 }
  have hS_dense : DenseRange S.subtype := by
    rw [denseRange_iff_closure_range, show Set.range S.subtype = (S : Set (L2 V)) by ext x; simp]
    have hcl := dense_span_schrodingerWeyl_gaussGround (V := V)
    exact congrArg SetLike.coe hcl
  have hS_ui : IsUniformInducing (S.subtypeL : S →L[ℂ] L2 V) :=
    (isometry_subtype_coe : Isometry (S.subtypeL : S → L2 V)).isUniformInducing
  let Φclm : L2 V →L[ℂ] W.cyclicSubspace v :=
    ContinuousLinearMap.extend (Φ₀.toContinuousLinearMap) S.subtypeL
  have hΦclm_apply : ∀ u : S, Φclm u.1 = Φ₀ u := fun u =>
    ContinuousLinearMap.extend_eq _ hS_dense hS_ui u
  have hΦclm_norm : ∀ x : L2 V, ‖Φclm x‖ = ‖x‖ := fun x =>
    DenseRange.induction_on hS_dense x
      (isClosed_eq Φclm.continuous.norm continuous_norm)
      fun u => by change ‖Φclm u.1‖ = ‖u.1‖; rw [hΦclm_apply, Φ₀.norm_map]; rfl
  let Φ : L2 V →ₗᵢ[ℂ] W.cyclicSubspace v :=
    { toLinearMap := Φclm.toLinearMap, norm_map' := hΦclm_norm }
  have hΦ_apply : ∀ u : S, Φ u.1 = Φ₀ u := hΦclm_apply
  have hΦ_gen : ∀ z : V × V, (Φ ((schrodingerWeyl V).op z (gaussGround V)) : H) = W.op z v := by
    intro z
    have hmem : (schrodingerWeyl V).op z (gaussGround V) ∈ S :=
      Submodule.subset_span ⟨z, rfl⟩
    rw [hΦ_apply ⟨_, hmem⟩]
    change (toFunS ⟨_, hmem⟩ : H) = W.op z v
    rw [htoFunS_spec ⟨_, hmem⟩ (Finsupp.single z 1) (by simp)]
    simp
  have hΦ_intertwine : ∀ (z : V × V) (ψ : L2 V),
      ((Φ ((schrodingerWeyl V).op z ψ) : W.cyclicSubspace v) : H) = W.op z (Φ ψ).1 := by
    intro z ψ
    have hS_int : ∀ x ∈ S, (Φ ((schrodingerWeyl V).op z x) : H) = W.op z (Φ x).1 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨w, rfl⟩
        rw [hΦ_gen w, (schrodingerWeyl V).op_apply_ccr, W.op_apply_ccr, map_smul,
          Submodule.coe_smul, hΦ_gen (z + w)]
      · simp
      · intro a b _ _ iha ihb
        rw [map_add, map_add, Submodule.coe_add, iha, ihb, map_add, Submodule.coe_add, map_add]
      · intro c a _ iha
        rw [map_smul, map_smul, Submodule.coe_smul, iha, map_smul, Submodule.coe_smul, map_smul]
    exact DenseRange.induction_on hS_dense ψ
      (isClosed_eq
        (continuous_subtype_val.comp (Φ.continuous.comp ((schrodingerWeyl V).op z).continuous))
        ((W.op z).continuous.comp (continuous_subtype_val.comp Φ.continuous)))
      fun u => hS_int u.1 u.2
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hmem : (y : H) ∈ closure (Set.range fun x : L2 V => (Φ x : H)) := by
      have hsp : Submodule.span ℂ (Set.range fun z : V × V => W.op z v) ≤
          (LinearMap.range Φ.toLinearMap).map (W.cyclicSubspace v).subtype := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨z, rfl⟩
        exact ⟨⟨W.op z v, W.op_mem_cyclicSubspace v z⟩,
          ⟨(schrodingerWeyl V).op z (gaussGround V), Subtype.ext (hΦ_gen z)⟩, rfl⟩
      have hcomp_iso : Isometry (fun x : L2 V => (Φ x : H)) := fun x y => by
        change edist (Φ x).1 (Φ y).1 = edist x y
        exact Φ.isometry x y
      have hcl_map : IsClosed (((LinearMap.range Φ.toLinearMap).map
          (W.cyclicSubspace v).subtype) : Set H) := by
        rw [show (((LinearMap.range Φ.toLinearMap).map
            (W.cyclicSubspace v).subtype) : Set H) = Set.range fun x : L2 V => (Φ x : H) by
          ext h; constructor
          · rintro ⟨⟨h', _⟩, ⟨x, hx⟩, rfl⟩; exact ⟨x, congrArg Subtype.val hx⟩
          · rintro ⟨x, rfl⟩; exact ⟨Φ x, ⟨x, rfl⟩, rfl⟩]
        exact Isometry.isClosedEmbedding hcomp_iso |>.isClosed_range
      have hy_in := Submodule.topologicalClosure_minimal
        (s := Submodule.span ℂ (Set.range fun z : V × V => W.op z v)) hsp hcl_map y.2
      exact hy_in |> fun ⟨y', hy', hyeq⟩ => by
        obtain ⟨x, hx⟩ := hy'
        exact subset_closure ⟨x, by
          change (Φ.toLinearMap x : H) = y.1
          rw [hx]; exact hyeq⟩
    have hcomp_iso : Isometry (fun x : L2 V => (Φ x : H)) := fun x y => by
      change edist (Φ x).1 (Φ y).1 = edist x y
      exact Φ.isometry x y
    have hcl_H : IsClosed (Set.range fun x : L2 V => (Φ x : H)) :=
      (Isometry.isClosedEmbedding hcomp_iso).isClosed_range
    rw [hcl_H.closure_eq] at hmem
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨LinearIsometryEquiv.ofSurjective Φ hΦ_surj, fun z ψ => hΦ_intertwine z ψ⟩

/-- Completeness of the orthogonal sum of cyclic subspaces over all vacuum vectors. -/
theorem iSup_cyclicSubspace_eq_top (W : WeylSystem V H) :
    (⨆ (v : {u : H // vacuumProj W u = u}), W.cyclicSubspace v.1).topologicalClosure = ⊤ := by
  set M := (⨆ (v : {u : H // vacuumProj W u = u}), W.cyclicSubspace v.1).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have hM_inv : ∀ z : V × V, ∀ x ∈ M, W.op z x ∈ M := by
    intro z x hx
    have hsub : ⨆ (v : {u : H // vacuumProj W u = u}), W.cyclicSubspace v.1 ≤
        M.comap (W.op z).toLinearMap := by
      refine iSup_le fun v y hy => ?_
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem v (W.cyclicSubspace_invariant v.1 z hy))
    exact Submodule.topologicalClosure_minimal
      (s := ⨆ (v : {u : H // vacuumProj W u = u}), W.cyclicSubspace v.1)
      hsub (hM_closed.preimage (W.op z).continuous) hx
  have hK_closed : IsClosed (Mᗮ : Set H) := Submodule.isClosed_orthogonal M
  have hK_inv : ∀ z : V × V, ∀ x ∈ Mᗮ, W.op z x ∈ Mᗮ := by
    intro z x hx y hy
    rw [W.inner_op_right]
    exact hx _ (hM_inv (-z) y hy)
  have hK_bot : Mᗮ = ⊥ := by
    by_contra hne
    have : CompleteSpace (Mᗮ) := hK_closed.completeSpace_coe
    have : Nontrivial (Mᗮ) := by
      have hne' : Mᗮ ≠ ⊥ := hne
      rw [Submodule.ne_bot_iff] at hne'
      obtain ⟨x, hx, hx0⟩ := hne'
      exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
    have hPne := vacuumProj_ne_zero (W.restrict Mᗮ hK_closed hK_inv)
    have hex : ∃ u : Mᗮ, vacuumProj (W.restrict Mᗮ hK_closed hK_inv) u ≠ 0 := by
      by_contra! hall; apply hPne; apply ContinuousLinearMap.ext; intro u; exact hall u
    obtain ⟨u, hu⟩ := hex
    let v : Mᗮ := vacuumProj (W.restrict Mᗮ hK_closed hK_inv) u
    have hv_fix : vacuumProj W v.1 = v.1 := by
      rw [← vacuumProj_restrict_coe W Mᗮ hK_closed hK_inv v]
      congr 1
      change (vacuumProj (W.restrict Mᗮ hK_closed hK_inv) ∘L
        vacuumProj (W.restrict Mᗮ hK_closed hK_inv)) u = _
      rw [vacuumProj_idem]
    have hv_in_M : v.1 ∈ M :=
      Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem ⟨v.1, hv_fix⟩ (W.mem_cyclicSubspace_self v.1))
    have hv_zero : v.1 = 0 := inner_self_eq_zero.mp (v.2 v.1 hv_in_M)
    exact hu (Subtype.ext hv_zero)
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have h := Submodule.orthogonal_orthogonal M
  rw [hK_bot, Submodule.bot_orthogonal_eq_top] at h
  exact h.symm

/-- **Stone–von Neumann Uniqueness Theorem** for irreducible continuous Weyl systems. -/
theorem stone_von_neumann_irreducible [Nontrivial H] (W : WeylSystem V H)
    (hirr : W.IsIrreducible) :
    ∃ U : L2 V ≃ₗᵢ[ℂ] H,
      ∀ (z : V × V) (ψ : L2 V), U ((schrodingerWeyl V).op z ψ) = W.op z (U ψ) := by
  have hne := vacuumProj_ne_zero W
  have hex : ∃ u : H, vacuumProj W u ≠ 0 := by
    by_contra! hall; apply hne; ext u; exact hall u
  obtain ⟨u, hu⟩ := hex
  let v : H := (‖vacuumProj W u‖ : ℂ)⁻¹ • vacuumProj W u
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv_fix : vacuumProj W v = v := by
    dsimp only [v]
    rw [map_smul]
    congr 1
    exact congrArg (fun T : H →L[ℂ] H => T u) (vacuumProj_idem W)
  have hcyc_top : W.cyclicSubspace v = ⊤ := by
    rcases hirr (W.cyclicSubspace v) (Submodule.isClosed_topologicalClosure _)
      (fun z _ hx => W.cyclicSubspace_invariant v z hx) with hbot | htop
    · have hv0 : v = 0 := by
        have := W.mem_cyclicSubspace_self v
        rw [hbot, Submodule.mem_bot] at this; exact this
      simp [hv0] at hv_norm
    · exact htop
  obtain ⟨U₀, hU₀⟩ := exists_cyclicIntertwiner W hv_fix hv_norm
  let eTop : W.cyclicSubspace v ≃ₗᵢ[ℂ] H :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, by rw [hcyc_top]; exact Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  refine ⟨U₀.trans eTop, fun z ψ => hU₀ z ψ⟩

/-- **Theorem 1.1 (`thm:q2-stone-von-neumann`)**: Continuous Weyl–Heisenberg structure,
Gaussian vacuum projection, irreducibility, Schur's lemma, multiplicity decomposition, and
Stone–von Neumann uniqueness. -/
theorem thm_stone_von_neumann [Nontrivial H] (W : WeylSystem V H) :
    ((schrodingerWeyl V).IsIrreducible ∧
      (∀ T : L2 V →L[ℂ] L2 V,
        (∀ z : V × V, T ∘L (schrodingerWeyl V).op z = (schrodingerWeyl V).op z ∘L T) →
        ∃ c : ℂ, T = c • 1)) ∧
    ((vacuumProj W).adjoint = vacuumProj W ∧
      vacuumProj W ∘L vacuumProj W = vacuumProj W ∧
      vacuumProj W ≠ 0 ∧
      (∀ a : V × V,
        vacuumProj W ∘L W.op a ∘L vacuumProj W =
          Complex.exp (-((‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 : ℝ) : ℂ) / 4) • vacuumProj W)) ∧
    ((⨆ (v : {u : H // vacuumProj W u = u}), W.cyclicSubspace v.1).topologicalClosure = ⊤) ∧
    (W.IsIrreducible →
      ∃ U : L2 V ≃ₗᵢ[ℂ] H,
        ∀ (z : V × V) (ψ : L2 V), U ((schrodingerWeyl V).op z ψ) = W.op z (U ψ)) :=
  ⟨⟨schrodingerWeyl_isIrreducible, schur_schrodingerWeyl⟩,
   ⟨vacuumProj_adjoint W, vacuumProj_idem W, vacuumProj_ne_zero W,
     vacuumProj_comp_op_comp_vacuumProj W⟩,
   iSup_cyclicSubspace_eq_top W,
   stone_von_neumann_irreducible W⟩

end StoneVonNeumann

end BotgeQuantum2Lean.PhaseSpace
