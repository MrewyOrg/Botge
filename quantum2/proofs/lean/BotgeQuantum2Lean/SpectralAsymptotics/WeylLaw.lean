/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.SchattenIdeals
public import BotgeQuantum2Lean.SpectralAsymptotics.IntegralOperators
public import BotgeQuantum2Lean.SpectralAsymptotics.HamiltonianFlow
public import BotgeQuantum2Lean.PhaseSpace.Mehler
public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bargmann–Hermite Basis and Semiclassical Weyl Law

Constructs the `n`-dimensional Hermite–Bargmann orthonormal eigenbasis of the quantum harmonic
oscillator directly via `n`-torus Cauchy integrals (zero polar coordinates, zero identity theorem),
computes the exact simplex eigenvalue count and classical phase-space volume, and proves three
forms of the semiclassical Weyl law:

* `hermiteBasis n`: orthonormal Hilbert basis of `L²(ℝⁿ)` diagonalizing `harmOscHamiltonian n`
  with exact eigenvalues `∑ j, α j + n / 2`.
* `volume_harmOsc_sublevel`: exact Liouville phase-space volume
  `vol {H_cl ≤ E} = (2πE)ⁿ / n!`.
* `weyl_counting_harmOsc`: eigenvalue counting Weyl law
  `(2πℏ)ⁿ N_ℏ(E) → vol {H_cl ≤ E}` as `ℏ → 0⁺`.
* `oscGibbs_traceClass_and_trace` & `weyl_gibbs_trace_limit`: exact thermal Gibbs trace
  `Tr(e^{-β ℏ H_osc}) = (2 sinh(βℏ / 2))⁻ⁿ` and semiclassical limit
  `(2πℏ)ⁿ Tr(e^{-β ℏ H_osc}) → ∫ e^{-β H_cl}`.
* `thm_semiclassical_weyl_law`: capstone theorem (`thm:q2-semiclassical-weyl-law`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical

namespace BotgeQuantum2Lean.SpectralAsymptotics

/-! ### Bargmann rotation law for the Mehler propagator -/

/-- The complex phase-space map intertwines harmonic rotations with `U(1)` multiplication:
`phaseToComplex n (sympAction (harmRot n t) qp) = exp(i t) • phaseToComplex n qp`. -/
theorem phaseToComplex_sympAction_harmRot (n : ℕ) (t : ℝ) (qp : Rn n × Rn n) :
    phaseToComplex n (sympAction (harmRot n t) qp) =
      Complex.exp (Complex.I * (t : ℂ)) • phaseToComplex n qp := by
  have hrot : sympAction (harmRot n t) qp =
      (Real.cos t • qp.1 + Real.sin t • qp.2, -(Real.sin t • qp.1) + Real.cos t • qp.2) := by
    apply Prod.ext <;> ext j <;>
      simp [sympAction, harmRot, Matrix.fromBlocks_mulVec, sumToPhase, phaseToSum,
        Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  ext j
  rw [hrot, phaseToComplex_apply, PiLp.smul_apply, smul_eq_mul, phaseToComplex_apply]
  have hexp : Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  rw [hexp]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hI]; ring

/-- **Bargmann rotation law** for the Mehler propagator:
`B(U_osc(t) ψ)(z) = e^{-i n t / 2} Bψ(e^{-i t} z)`. -/
theorem bargmannTransform_mehlerOp (n : ℕ) (t : ℝ) (ψ : L2 (Rn n)) (z : Cn n) :
    bargmannTransform (mehlerOp n t ψ) z =
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2) *
        bargmannTransform ψ (Complex.exp (-Complex.I * (t : ℂ)) • z) := by
  set qp : Rn n × Rn n := (phaseToComplex n).symm z
  have hqp : phaseToComplex n qp = z := (phaseToComplex n).apply_symm_apply z
  have hqp' : phaseToComplex n (sympAction (harmRot n (-t)) qp) =
      Complex.exp (-Complex.I * (t : ℂ)) • z := by
    rw [phaseToComplex_sympAction_harmRot, hqp]
    congr 2; push_cast; ring
  have hnorm_eq : ‖Complex.exp (-Complex.I * (t : ℂ)) • z‖ = ‖z‖ := by
    rw [norm_smul, show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hL := cexp_mul_bargmannTransform (mehlerOp n t ψ) qp
  have hR := cexp_mul_bargmannTransform ψ (sympAction (harmRot n (-t)) qp)
  rw [hqp] at hL
  rw [hqp', hnorm_eq] at hR
  have hinv : mehlerOp n (-t) = (mehlerOp n t).symm := by
    apply LinearIsometryEquiv.ext; intro u
    apply (mehlerOp n t).injective
    rw [← mehlerOp_add, add_neg_cancel, mehlerOp_zero, (mehlerOp n t).apply_symm_apply]
  have hcov : mehlerOp n (-t) ((schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n))) =
      Complex.exp (-Complex.I * (n : ℂ) * ((-t : ℝ) : ℂ) / 2) •
        (schrodingerWeyl (Rn n)).op (sympAction (harmRot n (-t)) qp) (gaussGround (Rn n)) := by
    have h := (mehlerMetaplectic n (-t)).cov qp (gaussGround (Rn n))
    rw [mehlerMetaplectic_op, mehlerMetaplectic_symp, mehlerOp_gaussGround, map_smul] at h
    exact h
  have hinner : ⟪(schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n)), mehlerOp n t ψ⟫_ℂ =
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2) *
        ⟪(schrodingerWeyl (Rn n)).op (sympAction (harmRot n (-t)) qp) (gaussGround (Rn n)), ψ⟫_ℂ :=
    by
      calc ⟪(schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n)), mehlerOp n t ψ⟫_ℂ
          = ⟪(mehlerOp n t).symm ((schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n))), ψ⟫_ℂ := by
            rw [← (mehlerOp n t).symm.inner_map_map, (mehlerOp n t).symm_apply_apply]
        _ = ⟪mehlerOp n (-t) ((schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n))), ψ⟫_ℂ := by
            rw [hinv]
        _ = ⟪Complex.exp (-Complex.I * (n : ℂ) * ((-t : ℝ) : ℂ) / 2) •
              (schrodingerWeyl (Rn n)).op (sympAction (harmRot n (-t)) qp) (gaussGround (Rn n)),
              ψ⟫_ℂ := by rw [hcov]
        _ = (starRingEnd ℂ) (Complex.exp (-Complex.I * (n : ℂ) * ((-t : ℝ) : ℂ) / 2)) *
              ⟪(schrodingerWeyl (Rn n)).op (sympAction (harmRot n (-t)) qp) (gaussGround (Rn n)),
                ψ⟫_ℂ := inner_smul_left _ _ _
        _ = _ := by
            rw [← Complex.exp_conj]
            congr 2; simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hne : Complex.exp (-(‖z‖ ^ 2 : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [hL, hinner, ← hR]; ring

/-! ### `n`-Dimensional Hermite–Bargmann basis via `n`-torus Cauchy integrals -/

/-- Continuity of the Bargmann reproducing-kernel map `w ↦ K_w`. -/
theorem continuous_bargmannReproVec (n : ℕ) : Continuous (bargmannReproVec (n := n)) := by
  have hsq : ∀ w z : Cn n,
      ‖bargmannReproVec w - bargmannReproVec z‖ ^ 2 =
        Real.exp (‖w‖ ^ 2) + Real.exp (‖z‖ ^ 2) - 2 * (Complex.exp ⟪w, z⟫_ℂ).re := fun w z => by
    have hinner : ∀ u v : Cn n, ⟪bargmannReproVec u, bargmannReproVec v⟫_ℂ =
        Complex.exp ⟪v, u⟫_ℂ := fun u v => by
      rw [← bargmannTransform_eq_inner_reproVec, bargmannTransform_reproVec]
    have hself : ∀ u : Cn n, ‖bargmannReproVec u‖ ^ 2 = Real.exp (‖u‖ ^ 2) := fun u => by
      have := hinner u u
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have : ((‖bargmannReproVec u‖ ^ 2 : ℝ) : ℂ) = ((Real.exp (‖u‖ ^ 2) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow, Complex.ofReal_exp] using this
      exact Complex.ofReal_injective this
    have h1 := norm_sub_sq (𝕜 := ℂ) (bargmannReproVec w) (bargmannReproVec z)
    rw [hself w, hself z, hinner w z] at h1
    change ‖bargmannReproVec w - bargmannReproVec z‖ ^ 2 =
      Real.exp (‖w‖ ^ 2) - 2 * (Complex.exp ⟪z, w⟫_ℂ).re + Real.exp (‖z‖ ^ 2) at h1
    have hconj : ⟪z, w⟫_ℂ = (starRingEnd ℂ) ⟪w, z⟫_ℂ := (inner_conj_symm z w).symm
    rw [hconj, Complex.exp_conj, Complex.conj_re] at h1
    linarith
  rw [Metric.continuous_iff]; intro z ε hε
  have hcont_f : Continuous fun w : Cn n =>
      Real.exp (‖w‖ ^ 2) + Real.exp (‖z‖ ^ 2) - 2 * (Complex.exp ⟪w, z⟫_ℂ).re := by
    have h1 : Continuous fun w : Cn n => Real.exp (‖w‖ ^ 2) := by fun_prop
    have h2 : Continuous fun w : Cn n => (Complex.exp ⟪w, z⟫_ℂ).re :=
      Complex.continuous_re.comp
        (Complex.continuous_exp.comp (continuous_id.inner continuous_const))
    exact (h1.add continuous_const).sub (continuous_const.mul h2)
  have hf0 : Real.exp (‖z‖ ^ 2) + Real.exp (‖z‖ ^ 2) - 2 * (Complex.exp ⟪z, z⟫_ℂ).re = 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    change Real.exp (‖z‖ ^ 2) + Real.exp (‖z‖ ^ 2) -
      2 * (Complex.exp ((‖z‖ : ℂ) ^ 2)).re = 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re]; ring
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont_f.continuousAt (ε ^ 2) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  rw [dist_eq_norm]
  have hlt := hδ_bd hw
  rw [hf0, dist_zero_right, Real.norm_of_nonneg (by rw [← hsq w z]; positivity), ← hsq w z] at hlt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Point on the `n`-torus inside `ℂⁿ`: `(e^{i θ_0}, …, e^{i θ_{n-1}})`. -/
def torusPt (n : ℕ) (θ : Fin n → ℝ) : Cn n :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm fun j => Complex.exp (Complex.I * (θ j : ℂ))

/-- Product measure on `[0, 2π]^n` (finite Lebesgue measure restricted to `(0, 2π)^n`). -/
def torusMeas (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))

instance (n : ℕ) : IsFiniteMeasure (torusMeas n) := by
  unfold torusMeas
  have : ∀ _ : Fin n, IsFiniteMeasure ((volume : Measure ℝ).restrict
      (Set.Ioo (0 : ℝ) (2 * Real.pi))) := fun _ =>
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- 1D Fourier orthogonality on `[0, 2π]`:
`∫_0^{2π} e^{i m θ} dθ = 2π` if `m = 0`, and `0` otherwise. -/
theorem integral_cexp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ : ℝ, HasDerivAt
        (fun s : ℝ => Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) / (Complex.I * (m : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (m : ℂ) * (s : ℂ))
          (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      exact (h1.cexp.div_const _).congr_deriv (by field_simp [hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi))]
    have hper : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- 1D Cauchy coefficient integral on `[0, 2π]`:
`∫_0^{2π} e^{i k θ} exp(w e^{-i θ}) dθ = 2π w^k / k!`. -/
theorem integral_cauchy_coeff (k : ℕ) (w : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (w * Complex.exp (-Complex.I * (θ : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ) * (w ^ k / (Nat.factorial k : ℂ)) := by
  let term : ℕ → ℝ → ℂ := fun m θ =>
    (w ^ m / (Nat.factorial m : ℂ)) *
      Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))
  have hpoint : ∀ θ : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (w * Complex.exp (-Complex.I * (θ : ℂ))) =
        ∑' m : ℕ, term m θ := fun θ => by
    rw [show Complex.exp (w * Complex.exp (-Complex.I * (θ : ℂ))) =
        NormedSpace.exp (w * Complex.exp (-Complex.I * (θ : ℂ))) from
          congrFun Complex.exp_eq_exp_ℂ _,
      NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [term]
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            (w ^ m * Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ))) / (Nat.factorial m : ℂ))
        = (w ^ m / (Nat.factorial m : ℂ)) *
            (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
              Complex.exp ((m : ℂ) * (-Complex.I * (θ : ℂ)))) := by ring
      _ = _ := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hswap : ∫ θ : ℝ, (∑' m : ℕ, term m θ) ∂μ1 = ∑' m : ℕ, ∫ θ : ℝ, term m θ ∂μ1 := by
    refine MeasureTheory.integral_tsum (fun m => ?_) ?_
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · have hbd : ∀ m : ℕ, ∫⁻ θ : ℝ, ‖term m θ‖ₑ ∂μ1 ≤
          ENNReal.ofReal (2 * Real.pi * (‖w‖ ^ m / (Nat.factorial m : ℝ))) := fun m => by
        calc ∫⁻ θ : ℝ, ‖term m θ‖ₑ ∂μ1
            = ∫⁻ _ : ℝ, ENNReal.ofReal (‖w‖ ^ m / (Nat.factorial m : ℝ)) ∂μ1 := by
              refine lintegral_congr fun θ => ?_
              rw [← ofReal_norm, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
                show Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
                  (((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          _ = ENNReal.ofReal (‖w‖ ^ m / (Nat.factorial m : ℝ)) * μ1 Set.univ :=
              lintegral_const _
          _ = ENNReal.ofReal (2 * Real.pi * (‖w‖ ^ m / (Nat.factorial m : ℝ))) := by
              rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
                ← ENNReal.ofReal_mul (by positivity), mul_comm]
          _ ≤ ENNReal.ofReal (2 * Real.pi * (‖w‖ ^ m / (Nat.factorial m : ℝ))) := le_rfl
      refine (lt_of_le_of_lt (tsum_le_tsum hbd) ?_).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        ((Real.summable_pow_div_factorial ‖w‖).mul_left (2 * Real.pi))]
      exact ENNReal.ofReal_lt_top
  have heval : ∀ m : ℕ, ∫ θ : ℝ, term m θ ∂μ1 =
      if m = k then ((2 * Real.pi : ℝ) : ℂ) * (w ^ k / (Nat.factorial k : ℂ)) else 0 := fun m => by
    rw [show ∫ θ : ℝ, term m θ ∂μ1 = ∫ θ in (0 : ℝ)..(2 * Real.pi), term m θ by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]]
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hne, hmk]
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  calc ∫ θ : ℝ, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            Complex.exp (w * Complex.exp (-Complex.I * (θ : ℂ))) ∂μ1
      = ∫ θ : ℝ, ∑' m : ℕ, term m θ ∂μ1 := integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∑' m : ℕ, ∫ θ : ℝ, term m θ ∂μ1 := hswap
    _ = ∑' m : ℕ, if m = k then
          ((2 * Real.pi : ℝ) : ℂ) * (w ^ k / (Nat.factorial k : ℂ)) else 0 :=
        tsum_congr heval
    _ = ((2 * Real.pi : ℝ) : ℂ) * (w ^ k / (Nat.factorial k : ℂ)) := tsum_ite_eq k _

/-- The `n`-dimensional Hermite–Bargmann vector `h_α ∈ L²(ℝⁿ)`, defined via the `n`-torus
Cauchy integral of Bargmann reproducing kernels. -/
def hermiteVec (n : ℕ) (α : Fin n → ℕ) : L2 (Rn n) :=
  (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℝ) : ℂ) •
    ∫ θ : Fin n → ℝ,
      (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ) ∂torusMeas n

private theorem continuous_torusPt (n : ℕ) : Continuous (torusPt n) :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm.continuous.comp
    (continuous_pi fun j => Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))

private theorem integrable_hermiteIntegrand (n : ℕ) (α : Fin n → ℕ) :
    Integrable (fun θ : Fin n → ℝ =>
      (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ)) (torusMeas n) := by
  have hcont_c : Continuous fun θ : Fin n → ℝ =>
      ∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ))) := by
    have hgen : ∀ s : Finset (Fin n), Continuous fun θ : Fin n → ℝ =>
        ∏ j ∈ s, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have h1 : Continuous fun θ : Fin n → ℝ =>
            Complex.exp (Complex.I * ((α a : ℂ) * (θ a : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))))
        exact (h1.mul ih).congr fun θ => by simp [Finset.prod_insert ha]
    exact hgen Finset.univ
  have hcont : Continuous (fun θ : Fin n → ℝ =>
      (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ)) :=
    hcont_c.smul ((continuous_bargmannReproVec n).comp (continuous_torusPt n))
  have hbd : ∀ θ : Fin n → ℝ,
      ‖(∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ)‖ = Real.exp ((n : ℝ) / 2) := fun θ => by
    rw [norm_smul, norm_prod]
    have h1 : ∏ j : Fin n, ‖Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))‖ = 1 :=
      Finset.prod_eq_one fun j _ => by
        rw [show Complex.I * ((α j : ℂ) * (θ j : ℂ)) =
          (((α j : ℝ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖bargmannReproVec (torusPt n θ)‖ = Real.exp ((n : ℝ) / 2) := by
      have hsq : ‖bargmannReproVec (torusPt n θ)‖ ^ 2 = Real.exp (‖torusPt n θ‖ ^ 2) := by
        have h := bargmannTransform_reproVec (torusPt n θ) (torusPt n θ)
        rw [bargmannTransform_eq_inner_reproVec, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K] at h
        have : ((‖bargmannReproVec (torusPt n θ)‖ ^ 2 : ℝ) : ℂ) =
            ((Real.exp (‖torusPt n θ‖ ^ 2) : ℝ) : ℂ) := by
          simpa [Complex.ofReal_pow, Complex.ofReal_exp] using h
        exact Complex.ofReal_injective this
      have hn : ‖torusPt n θ‖ ^ 2 = (n : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        have : ∀ j : Fin n, ‖torusPt n θ j‖ ^ 2 = 1 := fun j => by
          change ‖Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 = 1
          rw [show Complex.I * (θ j : ℂ) = ((θ j : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_pow]
        simp [this]
      rw [hn] at hsq
      have hsq' : (Real.exp ((n : ℝ) / 2)) ^ 2 = Real.exp (n : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [norm_nonneg (bargmannReproVec (torusPt n θ)), Real.exp_pos ((n : ℝ) / 2)]
    rw [h1, one_mul, h2]
  exact (integrable_const (Real.exp ((n : ℝ) / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun θ => (hbd θ).le)

/-- **Exact Bargmann transform of `hermiteVec`**:
`B(h_α)(z) = ∏ j, z_j^{α_j} / √(α_j!)`. -/
theorem bargmannTransform_hermiteVec (n : ℕ) (α : Fin n → ℕ) (z : Cn n) :
    bargmannTransform (hermiteVec n α) z =
      ∏ j : Fin n, z j ^ (α j) / (Real.sqrt (Nat.factorial (α j)) : ℂ) := by
  have hinner : bargmannTransform (hermiteVec n α) z =
      (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℝ) : ℂ) *
        ∫ θ : Fin n → ℝ,
          (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ))) *
            Complex.exp (z j * Complex.exp (-Complex.I * (θ j : ℂ)))) ∂torusMeas n := by
    rw [bargmannTransform_eq_inner_reproVec, hermiteVec, inner_smul_right]
    congr 1
    let L : L2 (Rn n) →L[ℂ] ℂ := innerSL ℂ (bargmannReproVec z)
    have hcomm := L.integral_comp_comm (integrable_hermiteIntegrand n α)
    change L (∫ θ : Fin n → ℝ, _ ∂torusMeas n) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change ⟪bargmannReproVec z,
      (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ)⟫_ℂ = _
    rw [inner_smul_right, ← bargmannTransform_eq_inner_reproVec, bargmannTransform_reproVec]
    rw [PiLp.inner_apply, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    rw [RCLike.inner_apply]
    change z j * (starRingEnd ℂ) (Complex.exp (Complex.I * (θ j : ℂ))) = _
    rw [← Complex.exp_conj]; simp
  rw [hinner]
  have hprod : ∫ θ : Fin n → ℝ,
        (∏ j : Fin n, Complex.exp (Complex.I * ((α j : ℂ) * (θ j : ℂ))) *
          Complex.exp (z j * Complex.exp (-Complex.I * (θ j : ℂ)))) ∂torusMeas n =
      ∏ j : Fin n, ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (α j : ℂ) * (t : ℂ)) *
          Complex.exp (z j * Complex.exp (-Complex.I * (t : ℂ))) := by
    let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))
    have : SigmaFinite μ1 := by
      have : IsFiniteMeasure μ1 :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    change ∫ θ : Fin n → ℝ,
        (∏ j : Fin n, (fun (j : Fin n) (t : ℝ) =>
          Complex.exp (Complex.I * ((α j : ℂ) * (t : ℂ))) *
            Complex.exp (z j * Complex.exp (-Complex.I * (t : ℂ)))) j (θ j))
        ∂Measure.pi (fun _ : Fin n => μ1) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (j : Fin n) (t : ℝ) =>
        Complex.exp (Complex.I * ((α j : ℂ) * (t : ℂ))) *
          Complex.exp (z j * Complex.exp (-Complex.I * (t : ℂ))))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    congr 1 with t; congr 2; ring
  rw [hprod]
  simp_rw [integral_cauchy_coeff]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpi : ((2 * Real.pi)⁻¹ ^ n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n = 1 := by
    rw [← mul_pow]; push_cast
    have hne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [inv_mul_cancel₀ hne, one_pow]
  have hsqrt_prod : ∀ s : Finset (Fin n),
      Real.sqrt (∏ j ∈ s, (Nat.factorial (α j) : ℝ)) =
        ∏ j ∈ s, Real.sqrt (Nat.factorial (α j)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (by positivity), ih]
  have hsqrt : (Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℂ) =
      ∏ j : Fin n, (Real.sqrt (Nat.factorial (α j)) : ℂ) := by
    rw [hsqrt_prod, Complex.ofReal_prod]
  rw [show (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℝ) : ℂ)
      = ((2 * Real.pi)⁻¹ ^ n : ℂ) *
        (Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℂ) by push_cast; rfl]
  calc ((2 * Real.pi)⁻¹ ^ n : ℂ) * (Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) ^ n *
            ∏ j : Fin n, z j ^ α j / (Nat.factorial (α j) : ℂ))
      = (((2 * Real.pi)⁻¹ ^ n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n) *
          ((∏ j : Fin n, (Real.sqrt (Nat.factorial (α j)) : ℂ)) *
            ∏ j : Fin n, z j ^ α j / (Nat.factorial (α j) : ℂ)) := by
        rw [hsqrt]; ring
    _ = ∏ j : Fin n, z j ^ α j / (Real.sqrt (Nat.factorial (α j)) : ℂ) := by
        rw [hpi, one_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hs_pos : (0 : ℝ) < Real.sqrt (Nat.factorial (α j)) := by positivity
        have hs_ne : (Real.sqrt (Nat.factorial (α j)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hs_pos.ne'
        have hfac : (Nat.factorial (α j) : ℂ) =
            (Real.sqrt (Nat.factorial (α j)) : ℂ) * (Real.sqrt (Nat.factorial (α j)) : ℂ) := by
          exact_mod_cast (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Nat.factorial (α j))).symm
        rw [hfac]; field_simp [hs_ne]

/-- **Orthonormality of `hermiteVec`**: proved directly from the `n`-torus Bochner integral
and 1D Fourier orthogonality (zero polar coordinates). -/
theorem hermiteVec_orthonormal (n : ℕ) : Orthonormal ℂ (hermiteVec n) := by
  rw [orthonormal_iff_ite]; intro α β
  have hinner : ⟪hermiteVec n α, hermiteVec n β⟫_ℂ =
      (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (β j) : ℝ)) : ℝ) : ℂ) *
        ∫ θ : Fin n → ℝ,
          (∏ j : Fin n, Complex.exp (Complex.I * ((β j : ℂ) * (θ j : ℂ))) *
            (starRingEnd ℂ) (torusPt n θ j ^ α j /
              (Real.sqrt (Nat.factorial (α j)) : ℂ))) ∂torusMeas n := by
    conv_lhs => rw [show hermiteVec n β =
      (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (β j) : ℝ)) : ℝ) : ℂ) •
        ∫ θ : Fin n → ℝ, _ ∂torusMeas n from rfl]
    rw [inner_smul_right]
    congr 1
    let L : L2 (Rn n) →L[ℂ] ℂ := innerSL ℂ (hermiteVec n α)
    rw [show ⟪hermiteVec n α, ∫ θ, _ ∂torusMeas n⟫_ℂ = L (∫ θ, _ ∂torusMeas n) from rfl,
      ← L.integral_comp_comm (integrable_hermiteIntegrand n β)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    change ⟪hermiteVec n α,
      (∏ j : Fin n, Complex.exp (Complex.I * ((β j : ℂ) * (θ j : ℂ)))) •
        bargmannReproVec (torusPt n θ)⟫_ℂ = _
    rw [inner_smul_right, ← inner_conj_symm, ← bargmannTransform_eq_inner_reproVec,
      bargmannTransform_hermiteVec, map_prod, ← Finset.prod_mul_distrib]
  rw [hinner]
  have hprod : ∫ θ : Fin n → ℝ,
        (∏ j : Fin n, Complex.exp (Complex.I * ((β j : ℂ) * (θ j : ℂ))) *
          (starRingEnd ℂ) (torusPt n θ j ^ α j /
            (Real.sqrt (Nat.factorial (α j)) : ℂ))) ∂torusMeas n =
      ∏ j : Fin n, ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹) *
          Complex.exp (Complex.I * (((β j : ℤ) - (α j : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))
    have : SigmaFinite μ1 := by
      have : IsFiniteMeasure μ1 :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    change ∫ θ : Fin n → ℝ,
        (∏ j : Fin n, (fun (j : Fin n) (t : ℝ) =>
          Complex.exp (Complex.I * ((β j : ℂ) * (t : ℂ))) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ)) ^ α j /
              (Real.sqrt (Nat.factorial (α j)) : ℂ))) j (θ j))
        ∂Measure.pi (fun _ : Fin n => μ1) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (j : Fin n) (t : ℝ) =>
        Complex.exp (Complex.I * ((β j : ℂ) * (t : ℂ))) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ)) ^ α j /
            (Real.sqrt (Nat.factorial (α j)) : ℂ)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    congr 1 with t
    rw [map_div₀, map_pow, ← Complex.exp_conj, Complex.conj_ofReal, ← Complex.exp_nat_mul]
    have hc : (starRingEnd ℂ) (Complex.I * (t : ℂ)) = -Complex.I * (t : ℂ) := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hc, div_eq_mul_inv, mul_comm _ (Real.sqrt _ : ℂ)⁻¹, ← mul_assoc,
      mul_comm _ (Real.sqrt _ : ℂ)⁻¹, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod]
  have h1d : ∀ j : Fin n,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹) *
          Complex.exp (Complex.I * (((β j : ℤ) - (α j : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      if α j = β j then
        ((2 * Real.pi : ℝ) : ℂ) * (Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹ else 0 := fun j => by
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases h : α j = β j
    · simp [h, mul_comm]
    · have hne : (β j : ℤ) - (α j : ℤ) ≠ 0 := by omega
      simp [hne, h]
  simp_rw [h1d]
  by_cases hαβ : α = β
  · subst hαβ; simp only [ite_true]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hsqrt_prod : ∀ s : Finset (Fin n),
        Real.sqrt (∏ j ∈ s, (Nat.factorial (α j) : ℝ)) =
          ∏ j ∈ s, Real.sqrt (Nat.factorial (α j)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.sqrt_mul (by positivity), ih]
    have hsqrt : (Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℂ) =
        ∏ j : Fin n, (Real.sqrt (Nat.factorial (α j)) : ℂ) := by
      rw [hsqrt_prod, Complex.ofReal_prod]
    have hpi : ((2 * Real.pi)⁻¹ ^ n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n = 1 := by
      rw [← mul_pow]; push_cast
      have hne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      rw [inv_mul_cancel₀ hne, one_pow]
    have hs_cancel : (∏ j : Fin n, (Real.sqrt (Nat.factorial (α j)) : ℂ)) *
        (∏ j : Fin n, (Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => mul_inv_cancel₀ ?_
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show (((2 * Real.pi)⁻¹ ^ n * Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℝ) : ℂ)
        = ((2 * Real.pi)⁻¹ ^ n : ℂ) *
          (Real.sqrt (∏ j : Fin n, (Nat.factorial (α j) : ℝ)) : ℂ) by push_cast; rfl, hsqrt]
    calc ((2 * Real.pi)⁻¹ ^ n : ℂ) * (∏ j, (Real.sqrt (Nat.factorial (α j)) : ℂ)) *
            (((2 * Real.pi : ℝ) : ℂ) ^ n * ∏ j, (Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹)
        = (((2 * Real.pi)⁻¹ ^ n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n) *
            ((∏ j, (Real.sqrt (Nat.factorial (α j)) : ℂ)) *
              ∏ j, (Real.sqrt (Nat.factorial (α j)) : ℂ)⁻¹) := by ring
      _ = 1 := by rw [hpi, hs_cancel, mul_one]
  · rw [ite_eq_right hαβ]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ β j := Function.ne_iff.mp hαβ
    have hzero : ∏ i : Fin n,
        (if α i = β i then ((2 * Real.pi : ℝ) : ℂ) * (Real.sqrt (Nat.factorial (α i)) : ℂ)⁻¹
          else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hzero, mul_zero]

/-- **Completeness of `hermiteVec`** via the Pythagoras Taylor-series approximation to `K_w`. -/
theorem hermiteVec_orthogonal_eq_bot (n : ℕ) :
    (Submodule.span ℂ (Set.range (hermiteVec n)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ψ hψ
  have hzero_α : ∀ α : Fin n → ℕ, ⟪hermiteVec n α, ψ⟫_ℂ = 0 := fun α =>
    hψ (hermiteVec n α) (Submodule.subset_span ⟨α, rfl⟩)
  have hBzero : ∀ w : Cn n, bargmannTransform ψ w = 0 := fun w => by
    let S : ℕ → Finset (Fin n → ℕ) := fun M => Fintype.piFinset fun _ : Fin n => Finset.range M
    let c : (Fin n → ℕ) → ℂ := fun α =>
      ∏ j : Fin n, star (w j) ^ α j / (Real.sqrt (Nat.factorial (α j)) : ℂ)
    let P : ℕ → L2 (Rn n) := fun M => ∑ α ∈ S M, c α • hermiteVec n α
    have hP_ortho : ∀ M : ℕ, ⟪P M, ψ⟫_ℂ = 0 := fun M => by
      dsimp only [P]; rw [sum_inner]
      exact Finset.sum_eq_zero fun α _ => by rw [inner_smul_left, hzero_α α, mul_zero]
    have hP_dist : ∀ M : ℕ, ‖bargmannReproVec w - P M‖ ^ 2 =
        Real.exp (‖w‖ ^ 2) - ∏ j : Fin n, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ)
        := fun M => by
      have horth := orthonormal_iff_ite.mp (hermiteVec_orthonormal n)
      have hK_norm : ‖bargmannReproVec w‖ ^ 2 = Real.exp (‖w‖ ^ 2) := by
        have h := bargmannTransform_reproVec w w
        rw [bargmannTransform_eq_inner_reproVec, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K] at h
        have : ((‖bargmannReproVec w‖ ^ 2 : ℝ) : ℂ) = ((Real.exp (‖w‖ ^ 2) : ℝ) : ℂ) := by
          simpa [Complex.ofReal_pow, Complex.ofReal_exp] using h
        exact Complex.ofReal_injective this
      have hKP : ⟪bargmannReproVec w, P M⟫_ℂ =
          ((∏ j : Fin n, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        dsimp only [P]; rw [inner_sum]
        have hterm : ∀ α : Fin n → ℕ, ⟪bargmannReproVec w, c α • hermiteVec n α⟫_ℂ =
            ∏ j : Fin n, (((‖w j‖ ^ 2) ^ α j / (Nat.factorial (α j) : ℝ) : ℝ) : ℂ) := fun α => by
          rw [inner_smul_right, ← bargmannTransform_eq_inner_reproVec, bargmannTransform_hermiteVec]
          dsimp only [c]; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hst : star (w j) * w j = ((‖w j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
          have hsq : (Real.sqrt (Nat.factorial (α j)) : ℂ) *
              (Real.sqrt (Nat.factorial (α j)) : ℂ) = (Nat.factorial (α j) : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Nat.factorial (α j))
          rw [div_mul_div_comm, ← mul_pow, hst, hsq]; push_cast; rfl
        simp_rw [hterm]
        have hfp : ∀ {R : Type} [CommSemiring R] (m : ℕ) (f : Fin m → ℕ → R),
            ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range M), ∏ j : Fin m, f j (α j) =
              ∏ j : Fin m, ∑ k ∈ Finset.range M, f j k := by
          intro R _ m f; induction m with
          | zero => simp [Fintype.piFinset]
          | succ m ih =>
            let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
              { toFun := fun p => Fin.cons p.1 p.2
                invFun := fun α => (α 0, fun j => α j.succ)
                left_inv := fun ⟨_, _⟩ => by simp
                right_inv := fun α => by ext j; cases j using Fin.cases <;> simp }
            have hmem : ∀ p : ℕ × (Fin m → ℕ),
                e p ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range M) ↔
                p ∈ (Finset.range M) ×ˢ (Fintype.piFinset fun _ : Fin m => Finset.range M) :=
              fun ⟨a, β⟩ => by
                simp only [e, Equiv.coe_fn_mk, Fintype.mem_piFinset, Finset.mem_product,
                  Finset.mem_range]
                constructor
                · intro h; exact ⟨h 0, fun j => h j.succ⟩
                · rintro ⟨ha, hβ⟩ j; cases j using Fin.cases with
                  | zero => simpa using ha
                  | succ j => simpa using hβ j
            have hsum_eq : ∑ α ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range M),
                  ∏ j : Fin (m + 1), f j (α j) =
                ∑ p ∈ (Finset.range M) ×ˢ (Fintype.piFinset fun _ : Fin m => Finset.range M),
                  f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) :=
              (Finset.sum_nbij' (fun α => (α 0, fun j => α j.succ)) e
                (fun α hα => by
                  simp only [Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range] at hα ⊢
                  exact ⟨hα 0, fun j => hα j.succ⟩)
                (fun p hp => (hmem p).mpr hp)
                (fun α _ => e.right_inv α)
                (fun p _ => e.left_inv p)
                (fun α _ => by simp [Fin.prod_univ_succ]))
            rw [hsum_eq, Finset.sum_product, Fin.prod_univ_succ, ← ih (fun j => f j.succ)]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [S]
        rw [hfp n (fun j k => (((‖w j‖ ^ 2) ^ k / k.factorial : ℝ) : ℂ))]; push_cast; rfl
      have hPP : ‖P M‖ ^ 2 =
          ∏ j : Fin n, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ) := by
        have h := @inner_self_eq_norm_sq_to_K ℂ (L2 (Rn n)) _ _ _ (P M)
        have hsum : ⟪P M, P M⟫_ℂ = ∑ α ∈ S M, ((‖c α‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [P]; rw [sum_inner]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [inner_sum, Finset.sum_eq_single α]
          · rw [inner_smul_left, inner_smul_right, horth α α, ite_eq_left rfl, mul_one,
              Complex.conj_mul']; push_cast; rfl
          · intro β _ hβα
            rw [inner_smul_left, inner_smul_right, horth α β, ite_eq_right hβα.symm,
              mul_zero, mul_zero]
          · intro hna; exact absurd hα hna
        rw [hsum] at h
        have hre : ∑ α ∈ S M, ‖c α‖ ^ 2 = ‖P M‖ ^ 2 := by
          have : ((∑ α ∈ S M, ‖c α‖ ^ 2 : ℝ) : ℂ) = ((‖P M‖ ^ 2 : ℝ) : ℂ) := by
            simpa [Complex.ofReal_sum, Complex.ofReal_pow] using h
          exact Complex.ofReal_injective this
        have hnorm_c : ∀ α : Fin n → ℕ, ‖c α‖ ^ 2 =
            ∏ j : Fin n, (‖w j‖ ^ 2) ^ α j / (Nat.factorial (α j) : ℝ) := fun α => by
          dsimp only [c]; rw [norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [norm_div, norm_pow, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, ← pow_mul, mul_comm (α j) 2,
            pow_mul, Real.sq_sqrt (by positivity)]
        rw [← hre]
        simp_rw [hnorm_c]
        have hfp : ∀ (m : ℕ) (f : Fin m → ℕ → ℝ),
            ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range M), ∏ j : Fin m, f j (α j) =
              ∏ j : Fin m, ∑ k ∈ Finset.range M, f j k := by
          intro m f; induction m with
          | zero => simp [Fintype.piFinset]
          | succ m ih =>
            let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
              { toFun := fun p => Fin.cons p.1 p.2
                invFun := fun α => (α 0, fun j => α j.succ)
                left_inv := fun ⟨_, _⟩ => by simp
                right_inv := fun α => by ext j; cases j using Fin.cases <;> simp }
            have hmem : ∀ p : ℕ × (Fin m → ℕ),
                e p ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range M) ↔
                p ∈ (Finset.range M) ×ˢ (Fintype.piFinset fun _ : Fin m => Finset.range M) :=
              fun ⟨a, β⟩ => by
                simp only [e, Equiv.coe_fn_mk, Fintype.mem_piFinset, Finset.mem_product,
                  Finset.mem_range]
                constructor
                · intro h; exact ⟨h 0, fun j => h j.succ⟩
                · rintro ⟨ha, hβ⟩ j; cases j using Fin.cases with
                  | zero => simpa using ha
                  | succ j => simpa using hβ j
            have hsum_eq : ∑ α ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range M),
                  ∏ j : Fin (m + 1), f j (α j) =
                ∑ p ∈ (Finset.range M) ×ˢ (Fintype.piFinset fun _ : Fin m => Finset.range M),
                  f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) :=
              (Finset.sum_nbij' (fun α => (α 0, fun j => α j.succ)) e
                (fun α hα => by
                  simp only [Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range] at hα ⊢
                  exact ⟨hα 0, fun j => hα j.succ⟩)
                (fun p hp => (hmem p).mpr hp)
                (fun α _ => e.right_inv α)
                (fun p _ => e.left_inv p)
                (fun α _ => by simp [Fin.prod_univ_succ]))
            rw [hsum_eq, Finset.sum_product, Fin.prod_univ_succ, ← ih (fun j => f j.succ)]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        exact hfp n (fun j k => (‖w j‖ ^ 2) ^ k / k.factorial)
      have hsub := norm_sub_sq (𝕜 := ℂ) (bargmannReproVec w) (P M)
      rw [hK_norm, hPP, hKP] at hsub
      change ‖bargmannReproVec w - P M‖ ^ 2 =
        Real.exp (‖w‖ ^ 2) -
          2 * ((∏ j : Fin n,
            ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ).re +
          ∏ j : Fin n, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ) at hsub
      rw [Complex.ofReal_re] at hsub
      linarith
    have htend : Tendsto (fun M => ‖bargmannReproVec w - P M‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hP_dist]
      have hprod_lim : ∀ s : Finset (Fin n), Tendsto (fun M =>
          ∏ j ∈ s, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ))
          atTop (𝓝 (∏ j ∈ s, Real.exp (‖w j‖ ^ 2))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have ha_lim : Tendsto (fun M =>
              ∑ k ∈ Finset.range M, (‖w a‖ ^ 2) ^ k / (k.factorial : ℝ))
              atTop (𝓝 (Real.exp (‖w a‖ ^ 2))) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (‖w a‖ ^ 2)).hasSum.tendsto_sum_nat
          simpa [Finset.prod_insert ha] using ha_lim.mul ih
      have hpl := hprod_lim Finset.univ
      rw [← Real.exp_sum, ← EuclideanSpace.norm_sq_eq] at hpl
      have hsub_lim : Tendsto (fun M => Real.exp (‖w‖ ^ 2) -
            ∏ j : Fin n, ∑ k ∈ Finset.range M, (‖w j‖ ^ 2) ^ k / (k.factorial : ℝ))
          atTop (𝓝 (Real.exp (‖w‖ ^ 2) - Real.exp (‖w‖ ^ 2))) :=
        (tendsto_const_nhds (x := Real.exp (‖w‖ ^ 2))).sub hpl
      rwa [sub_self] at hsub_lim
    have hbd : ∀ M : ℕ, ‖bargmannTransform ψ w‖ ≤ ‖bargmannReproVec w - P M‖ * ‖ψ‖ := fun M => by
      rw [bargmannTransform_eq_inner_reproVec,
        show ⟪bargmannReproVec w, ψ⟫_ℂ = ⟪bargmannReproVec w - P M, ψ⟫_ℂ by
          rw [inner_sub_left, hP_ortho M, sub_zero]]
      exact norm_inner_le_norm _ _
    have hnorm_lim : Tendsto (fun M => ‖bargmannReproVec w - P M‖ * ‖ψ‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend
      simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hsqrt
      simpa using hsqrt.mul_const ‖ψ‖
    exact norm_le_zero_iff.mp (ge_of_tendsto hnorm_lim (Eventually.of_forall hbd))
  have hnorm := (bargmann_inner_eq ψ ψ).2
  have h0 : ⟪ψ, ψ⟫_ℂ = 0 := by rw [← hnorm]; simp [hBzero]
  exact inner_self_eq_zero.mp h0

/-- The `n`-dimensional Hermite–Bargmann orthonormal Hilbert basis of `L²(ℝⁿ)`. -/
def hermiteBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (L2 (Rn n)) :=
  HilbertBasis.mkOfOrthogonalEqBot (hermiteVec_orthonormal n) (hermiteVec_orthogonal_eq_bot n)

theorem hermiteBasis_apply (n : ℕ) (α : Fin n → ℕ) :
    hermiteBasis n α = hermiteVec n α := by
  simp [hermiteBasis]

/-- Injectivity of the Bargmann transform on `L²(ℝⁿ)`. -/
theorem bargmannTransform_injective (n : ℕ) {ψ₁ ψ₂ : L2 (Rn n)}
    (h : ∀ z : Cn n, bargmannTransform ψ₁ z = bargmannTransform ψ₂ z) : ψ₁ = ψ₂ := by
  have hsub : ∀ z : Cn n, bargmannTransform (ψ₁ - ψ₂) z = 0 := fun z => by
    rw [bargmannTransform_eq_inner_reproVec, inner_sub_right,
      ← bargmannTransform_eq_inner_reproVec, ← bargmannTransform_eq_inner_reproVec, h z, sub_self]
  have h0 : ⟪ψ₁ - ψ₂, ψ₁ - ψ₂⟫_ℂ = 0 := by rw [← (bargmann_inner_eq _ _).2]; simp [hsub]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Exact Mehler evolution on Hermite states:
`U_osc(t) h_α = exp(-i t (∑ α_j + n / 2)) h_α`. -/
theorem mehlerOp_hermiteVec (n : ℕ) (t : ℝ) (α : Fin n → ℕ) :
    mehlerOp n t (hermiteVec n α) =
      Complex.exp (-Complex.I * (t : ℂ) * (((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2 : ℝ) : ℂ)) •
        hermiteVec n α := by
  apply bargmannTransform_injective n; intro z
  rw [bargmannTransform_mehlerOp, bargmannTransform_hermiteVec,
    bargmannTransform_eq_inner_reproVec, inner_smul_right,
    ← bargmannTransform_eq_inner_reproVec, bargmannTransform_hermiteVec]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_nat_mul,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Every Hermite vector lies in the domain of `harmOscHamiltonian n` with exact eigenvalue
`(∑ j, α j) + n / 2`. -/
theorem harmOscHamiltonian_hermiteVec (n : ℕ) (α : Fin n → ℕ) :
    ∃ hmem : hermiteVec n α ∈ (harmOscHamiltonian n).domain,
      harmOscHamiltonian n ⟨hermiteVec n α, hmem⟩ =
        (((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2 : ℝ) : ℂ) • hermiteVec n α := by
  set E : ℝ := (∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2
  have hderiv : HasDerivAt (fun t : ℝ => (mehlerGroup n) t (hermiteVec n α))
      (-Complex.I • ((E : ℂ) • hermiteVec n α)) 0 := by
    have heq : (fun t : ℝ => (mehlerGroup n) t (hermiteVec n α)) =
        fun t : ℝ => Complex.exp ((-Complex.I * (E : ℂ)) * (t : ℂ)) • hermiteVec n α := by
      funext t; change mehlerOp n t (hermiteVec n α) = _
      rw [mehlerOp_hermiteVec]; congr 2; ring
    rw [heq]
    have hc : HasDerivAt (fun t : ℝ => Complex.exp ((-Complex.I * (E : ℂ)) * (t : ℂ)))
        ((-Complex.I * (E : ℂ)) * Complex.exp ((-Complex.I * (E : ℂ)) * 0)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (E : ℂ)) * (t : ℂ))
          (-Complex.I * (E : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I * (E : ℂ))
      simpa [mul_comm] using h1.cexp
    have hval : ((-Complex.I * (E : ℂ)) * Complex.exp ((-Complex.I * (E : ℂ)) * 0)) •
        hermiteVec n α = -Complex.I • ((E : ℂ) • hermiteVec n α) := by
      rw [mul_zero, Complex.exp_zero, mul_one, smul_smul]
    rw [← hval]; exact hc.smul_const (hermiteVec n α)
  have htend : Tendsto (fun t : ℝ =>
      ((t : ℂ)⁻¹) • ((mehlerGroup n) t (hermiteVec n α) - hermiteVec n α))
      (𝓝[≠] 0) (𝓝 (-Complex.I • ((E : ℂ) • hermiteVec n α))) := by
    refine hderiv.tendsto_slope_zero.congr fun t => ?_
    rw [zero_add, (mehlerGroup n).map_zero, one_apply_eq_self, ← Complex.ofReal_inv,
      Complex.coe_smul]
    rfl
  exact Core.UnitaryGroup.generator_eq_of_tendsto (mehlerGroup n) htend

/-! ### Simplex eigenvalue count and classical phase-space volume -/

/-- Exact eigenvalue `ℏ (∑ α_j + n / 2)` of `ℏ H_osc`. -/
def oscEigenval (n : ℕ) (h : ℝ) (α : Fin n → ℕ) : ℝ :=
  h * ((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2)

/-- Exact number of multi-indices `α ∈ ℕⁿ` with `∑ α_j ≤ K` is `C(K + n, n)`. -/
theorem card_simplex (n K : ℕ) :
    (Finset.filter (fun α : Fin n → ℕ => ∑ j : Fin n, α j ≤ K)
      (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1))).card =
      Nat.choose (K + n) n := by
  induction n generalizing K with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_le, Finset.filter_true,
        add_zero, Nat.choose_zero_right]
      simp [Fintype.piFinset]
  | succ n ih =>
      let S : Finset (Fin (n + 1) → ℕ) :=
        Finset.filter (fun α => ∑ j, α j ≤ K)
          (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (K + 1))
      have hpart : S.card = ∑ a ∈ Finset.range (K + 1),
          (Finset.filter (fun β : Fin n → ℕ => ∑ j, β j ≤ K - a)
            (Fintype.piFinset fun _ : Fin n => Finset.range (K - a + 1))).card := by
        let T := (Finset.range (K + 1)).sigma fun a =>
          Finset.filter (fun β : Fin n → ℕ => ∑ j, β j ≤ K - a)
            (Fintype.piFinset fun _ : Fin n => Finset.range (K - a + 1))
        have hbij : S.card = T.card := by
          refine Finset.card_bij (fun α _ => ⟨α 0, fun j => α j.succ⟩) ?_ ?_ ?_
          · intro α hα
            simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα
            simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
              Fintype.mem_piFinset]
            have hsum : α 0 + ∑ j : Fin n, α j.succ ≤ K := by
              simpa [Fin.sum_univ_succ] using hα.2
            refine ⟨by omega, fun j => ?_, by omega⟩
            have hj : α j.succ ≤ ∑ i : Fin n, α i.succ :=
              Finset.single_le_sum (f := fun i : Fin n => α i.succ)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          · intro α₁ _ α₂ _ h
            ext j; cases j using Fin.cases with
            | zero => exact congrArg Sigma.fst h
            | succ j =>
                have h2 := congrArg Sigma.snd h
                have : (fun i : Fin n => α₁ i.succ) = (fun i : Fin n => α₂ i.succ) := by
                  simpa using eq_of_heq (by simpa using h2)
                exact congrFun this j
          · intro ⟨a, β⟩ h
            simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
              Fintype.mem_piFinset] at h
            refine ⟨Fin.cons a β, ?_, by ext <;> simp⟩
            simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨fun j => ?_, by rw [Fin.sum_univ_succ]; simp; omega⟩
            cases j using Fin.cases with
            | zero => simp only [Fin.cons_zero, Order.lt_add_one_iff]; exact Nat.lt_succ_iff.mp h.1
            | succ j => simp; have := h.2.1 j; omega
        rw [hbij, Finset.card_sigma]
      change S.card = _
      rw [hpart]
      simp_rw [ih]
      have hhockey : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), Nat.choose (k + n) n =
          Nat.choose (m + (n + 1)) (n + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, show m + 1 + n = m + (n + 1) by omega,
              show m + 1 + (n + 1) = (m + (n + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have hrev : ∑ a ∈ Finset.range (K + 1), Nat.choose (K - a + n) n =
          ∑ k ∈ Finset.range (K + 1), Nat.choose (k + n) n := by
        rw [← Finset.sum_range_reflect (fun k => Nat.choose (k + n) n) (K + 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_range] at ha; congr 2
      rw [hrev, hhockey K]

/-- Eigenvalue counting function `N_ℏ(E) = #{α ∈ ℕⁿ : ℏ(∑ α_j + n/2) ≤ E}`. -/
def oscCount (n : ℕ) (h E : ℝ) : ℕ :=
  if h ≤ 0 ∨ E < h * (n : ℝ) / 2 then 0
  else Nat.choose (Nat.floor (E / h - (n : ℝ) / 2) + n) n

/-- Exact count of the finite sublevel set `{α ∈ ℕⁿ : oscEigenval n h α ≤ E}`. -/
theorem oscSublevel_card (n : ℕ) {h E : ℝ} (hh : 0 < h) (hE : h * (n : ℝ) / 2 ≤ E) :
    {α : Fin n → ℕ | oscEigenval n h α ≤ E}.Finite ∧
    {α : Fin n → ℕ | oscEigenval n h α ≤ E}.ncard = oscCount n h E := by
  set K : ℕ := Nat.floor (E / h - (n : ℝ) / 2)
  have hnonneg : 0 ≤ E / h - (n : ℝ) / 2 := by
    have : (n : ℝ) / 2 ≤ E / h := (le_div_iff₀ hh).mpr (by linarith)
    linarith
  have hiff : ∀ α : Fin n → ℕ, oscEigenval n h α ≤ E ↔ ∑ j : Fin n, α j ≤ K := fun α => by
    unfold oscEigenval
    constructor
    · intro hle
      have h1 : (∑ j : Fin n, (α j : ℝ)) ≤ E / h - (n : ℝ) / 2 := by
        have hmul : ((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2) * h ≤ E := by linarith
        have := (le_div_iff₀ hh).mpr hmul
        linarith
      exact Nat.le_floor (by exact_mod_cast h1)
    · intro hle
      have h1 : ((∑ j : Fin n, α j : ℕ) : ℝ) ≤ E / h - (n : ℝ) / 2 :=
        (by exact_mod_cast hle : ((∑ j : Fin n, α j : ℕ) : ℝ) ≤ (K : ℝ)).trans
          (Nat.floor_le hnonneg)
      have h2 : (∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2 ≤ E / h := by
        push_cast at h1; linarith
      linarith [(le_div_iff₀ hh).mp h2]
  let S : Finset (Fin n → ℕ) :=
    Finset.filter (fun α : Fin n → ℕ => ∑ j : Fin n, α j ≤ K)
      (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1))
  have hset : {α : Fin n → ℕ | oscEigenval n h α ≤ E} = (S : Set (Fin n → ℕ)) := by
    ext α; simp only [Set.mem_ofPred_eq, hiff, Finset.mem_coe, S, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => ⟨fun j => by
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega, h⟩,
      fun h => h.2⟩
  rw [hset]
  refine ⟨S.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset, card_simplex n K]
  unfold oscCount
  rw [ite_eq_right (by push Not; exact ⟨hh, hE⟩)]

/-- Exact classical Liouville phase-space volume of `{H_cl ≤ E}`:
`vol {z ∈ ℝ^{2n} : (‖q‖² + ‖p‖²) / 2 ≤ E} = (2πE)ⁿ / n!`. -/
theorem volume_harmOsc_sublevel (n : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    volume {z : Rn n × Rn n | harmOscCl n z ≤ E} =
      ENNReal.ofReal ((2 * Real.pi * E) ^ n / (n.factorial : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have huniv : {z : Rn 0 × Rn 0 | harmOscCl 0 z ≤ E} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, harmOscCl]
      have h1 : ‖z.1‖ = 0 := Subsingleton.elim z.1 0 ▸ norm_zero
      have h2 : ‖z.2‖ = 0 := Subsingleton.elim z.2 0 ▸ norm_zero
      rw [h1, h2]; norm_num; exact hE
    rw [huniv, ← Set.univ_prod_univ]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    change ((volume : Measure (Rn 0)).prod (volume : Measure (Rn 0))) (Set.univ ×ˢ Set.univ) = 1
    rw [Measure.prod_prod]
    have hv : (volume : Measure (Rn 0)) Set.univ = 1 := by
      have hmp := PiLp.volume_preserving_toLp (Fin 0)
      have hpre := hmp.measure_preimage (s := (Set.univ : Set (Rn 0)))
        MeasurableSet.univ.nullMeasurableSet
      rw [← hpre, Set.preimage_univ]
      exact (MeasureTheory.Measure.pi_univ (fun _ : Fin 0 => (volume : Measure ℝ))).trans (by simp)
    rw [hv, mul_one]
  · have hpos : 0 < 2 * n := by omega
    let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, hpos⟩⟩
    let eqv : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let e1 := MeasurableEquiv.toLp 2 (Rn n × Rn n)
    let e2L : WithLp 2 (Rn n × Rn n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
      (WithLp.linearEquiv 2 ℝ (Rn n × Rn n)).trans
        ((((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv).prodCongr
            ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv)).trans
          (((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ).symm).trans
            ((LinearEquiv.funCongrLeft ℝ ℝ eqv.symm).trans
              (EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearEquiv.symm)))
    let e2 : WithLp 2 (Rn n × Rn n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
      { toLinearEquiv := e2L
        norm_map' := fun x => by
          have hsq : ‖e2L x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
              EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            change ∑ i : Fin (2 * n),
                ‖Sum.elim x.ofLp.1.ofLp x.ofLp.2.ofLp (eqv.symm i)‖ ^ 2 = _
            rw [Equiv.sum_comp eqv.symm
              (fun s => ‖Sum.elim x.ofLp.1.ofLp x.ofLp.2.ofLp s‖ ^ 2),
              Fintype.sum_sum_type]
            rfl
          exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
            (le_of_sq_le_sq hsq.symm.le (norm_nonneg _)) }
    have hmp : MeasurePreserving (e2 ∘ e1) volume volume :=
      e2.measurePreserving.comp (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n))
    have hpre : {z : Rn n × Rn n | harmOscCl n z ≤ E} =
        (e2 ∘ e1) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (Real.sqrt (2 * E)) :=
      by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
          dist_zero_right, Function.comp_apply]
        have hnsq : ‖e2 (e1 z)‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
          rw [e2.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl
        unfold harmOscCl
        constructor
        · intro h
          have : ‖e2 (e1 z)‖ ^ 2 ≤ 2 * E := by linarith
          exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (by linarith)]) (Real.sqrt_nonneg _)
        · intro h
          have : ‖e2 (e1 z)‖ ^ 2 ≤ (Real.sqrt (2 * E)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          rw [Real.sq_sqrt (by linarith)] at this; linarith
    rw [hpre, hmp.measure_preimage (Metric.isClosed_closedBall.measurableSet.nullMeasurableSet),
      EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hgam : Real.Gamma ((↑(2 * n) : ℝ) / 2 + 1) = (n.factorial : ℝ) := by
      have : (↑(2 * n) : ℝ) / 2 + 1 = (n : ℝ) + 1 := by push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    rw [hgam, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_mul, Real.sq_sqrt (by linarith), pow_mul, Real.sq_sqrt Real.pi_pos.le]
    ring

/-- **Eigenvalue-counting Semiclassical Weyl Law** for the quantum harmonic oscillator:
`(2πℏ)ⁿ N_ℏ(E) → vol {H_cl ≤ E}` as `ℏ → 0⁺`. -/
theorem weyl_counting_harmOsc (n : ℕ) {E : ℝ} (hE : 0 < E) :
    Tendsto (fun h : ℝ => (2 * Real.pi * h) ^ n * (oscCount n h E : ℝ))
      (𝓝[>] 0) (𝓝 ((volume {z : Rn n × Rn n | harmOscCl n z ≤ E}).toReal)) := by
  rw [volume_harmOsc_sublevel n hE.le, ENNReal.toReal_ofReal (by positivity)]
  by_cases hn : n = 0
  · subst hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    unfold oscCount; simp [not_le.mpr hh', hE.le]
  · have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    let K : ℝ → ℕ := fun h => Nat.floor (E / h - (n : ℝ) / 2)
    have hchoose_lo : ∀ k : ℕ, (k : ℝ) ^ n / (n.factorial : ℝ) ≤ (Nat.choose (k + n) n : ℝ) := by
      intro k
      have hprod : k ^ n ≤ Nat.descFactorial (k + n) n := by
        rw [Nat.descFactorial_eq_prod_range]
        calc k ^ n = ∏ _i ∈ Finset.range n, k := by simp
          _ ≤ ∏ i ∈ Finset.range n, (k + n - i) :=
              Finset.prod_le_prod fun i hi => by
                simp only [Finset.mem_range] at hi; omega
      have hfac : Nat.choose (k + n) n * n.factorial = Nat.descFactorial (k + n) n := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hprod.trans_eq hfac.symm
    have hchoose_hi : ∀ k : ℕ, (Nat.choose (k + n) n : ℝ) ≤
        ((k : ℝ) + n) ^ n / (n.factorial : ℝ) := by
      intro k
      have hprod : Nat.descFactorial (k + n) n ≤ (k + n) ^ n := by
        rw [Nat.descFactorial_eq_prod_range]
        calc ∏ i ∈ Finset.range n, (k + n - i)
            ≤ ∏ _i ∈ Finset.range n, (k + n) :=
              Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
          _ = (k + n) ^ n := by simp
      have hfac : Nat.choose (k + n) n * n.factorial = Nat.descFactorial (k + n) n := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hfac.trans_le hprod
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlo_lim : Tendsto (fun h : ℝ => (2 * Real.pi * h * (K h : ℝ)) ^ n / (n.factorial : ℝ))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi * E) ^ n / (n.factorial : ℝ))) := by
      have hK_lim : Tendsto (fun h : ℝ => h * (K h : ℝ)) (𝓝[>] 0) (𝓝 E) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun h : ℝ => E - ((n : ℝ) / 2 + 1) * h)
          (h := fun h : ℝ => E - ((n : ℝ) / 2) * h) ?_ ?_ ?_ ?_
        · simpa using (tendsto_const_nhds (x := E)).sub (hid.const_mul ((n : ℝ) / 2 + 1))
        · simpa using (tendsto_const_nhds (x := E)).sub (hid.const_mul ((n : ℝ) / 2))
        · filter_upwards [self_mem_nhdsWithin] with h hh
          have hh' : 0 < h := hh
          have hlt := Nat.lt_floor_add_one (E / h - (n : ℝ) / 2)
          have h1 := mul_le_mul_of_nonneg_left hlt.le hh'.le
          have : h * (E / h - (n : ℝ) / 2) = E - (n : ℝ) / 2 * h := by field_simp [hh'.ne']
          linarith
        · have hmem : Set.Ioo (0 : ℝ) (2 * E / n) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (by positivity)
          filter_upwards [hmem] with h hh
          have hnn : 0 ≤ E / h - (n : ℝ) / 2 := by
            have : (n : ℝ) / 2 * h < E := by linarith [(lt_div_iff₀ hpos).mp hh.2]
            have := (le_div_iff₀ hh.1).mpr this.le; linarith
          have hle := Nat.floor_le hnn
          have h1 := mul_le_mul_of_nonneg_left hle hh.1.le
          have : h * (E / h - (n : ℝ) / 2) = E - (n : ℝ) / 2 * h := by field_simp [hh.1.ne']
          linarith
      exact (((hK_lim.const_mul (2 * Real.pi)).pow n).div_const _).congr fun h => by
        congr 2; ring
    have hhi_lim : Tendsto (fun h : ℝ =>
        (2 * Real.pi * h * ((K h : ℝ) + n)) ^ n / (n.factorial : ℝ))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi * E) ^ n / (n.factorial : ℝ))) := by
      have hK_lim : Tendsto (fun h : ℝ => h * ((K h : ℝ) + n)) (𝓝[>] 0) (𝓝 E) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun h : ℝ => E + ((n : ℝ) / 2 - 1) * h)
          (h := fun h : ℝ => E + ((n : ℝ) / 2) * h) ?_ ?_ ?_ ?_
        · simpa using (tendsto_const_nhds (x := E)).add (hid.const_mul ((n : ℝ) / 2 - 1))
        · simpa using (tendsto_const_nhds (x := E)).add (hid.const_mul ((n : ℝ) / 2))
        · filter_upwards [self_mem_nhdsWithin] with h hh
          have hh' : 0 < h := hh
          have hlt := Nat.lt_floor_add_one (E / h - (n : ℝ) / 2)
          have h1 := mul_le_mul_of_nonneg_left hlt.le hh'.le
          have : h * (E / h - (n : ℝ) / 2) = E - (n : ℝ) / 2 * h := by field_simp [hh'.ne']
          linarith
        · have hmem : Set.Ioo (0 : ℝ) (2 * E / n) ∈ 𝓝[>] (0 : ℝ) :=
            Ioo_mem_nhdsGT (by positivity)
          filter_upwards [hmem] with h hh
          have hnn : 0 ≤ E / h - (n : ℝ) / 2 := by
            have : (n : ℝ) / 2 * h < E := by linarith [(lt_div_iff₀ hpos).mp hh.2]
            have := (le_div_iff₀ hh.1).mpr this.le; linarith
          have hle := Nat.floor_le hnn
          have h1 := mul_le_mul_of_nonneg_left hle hh.1.le
          have : h * (E / h - (n : ℝ) / 2) = E - (n : ℝ) / 2 * h := by field_simp [hh.1.ne']
          linarith
      exact (((hK_lim.const_mul (2 * Real.pi)).pow n).div_const _).congr fun h => by
        congr 2; ring
    have hmem : Set.Ioo (0 : ℝ) (2 * E / n) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hmem] with h hh
      have hh' : 0 < h := hh.1
      have hcond : ¬(h ≤ 0 ∨ E < h * (n : ℝ) / 2) := by
        push Not; exact ⟨hh', by linarith [(lt_div_iff₀ hpos).mp hh.2]⟩
      unfold oscCount; rw [ite_eq_right hcond]
      have h1 := mul_le_mul_of_nonneg_left (hchoose_lo (K h))
        (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi * h) n)
      refine le_trans (le_of_eq ?_) h1
      rw [← mul_div_assoc, ← mul_pow]
    · filter_upwards [hmem] with h hh
      have hh' : 0 < h := hh.1
      have hcond : ¬(h ≤ 0 ∨ E < h * (n : ℝ) / 2) := by
        push Not; exact ⟨hh', by linarith [(lt_div_iff₀ hpos).mp hh.2]⟩
      unfold oscCount; rw [ite_eq_right hcond]
      have h1 := mul_le_mul_of_nonneg_left (hchoose_hi (K h))
        (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi * h) n)
      refine h1.trans (le_of_eq ?_)
      rw [← mul_div_assoc, ← mul_pow]

/-! ### Thermal Gibbs trace law and Weyl limit -/

theorem summable_oscGibbs (n : ℕ) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) :
    Summable fun α : Fin n → ℕ => ‖(Real.exp (-β * oscEigenval n h α) : ℂ)‖ := by
  have h1d : Summable fun k : ℕ => (Real.exp (-β * h)) ^ k := summable_geometric_of_lt_one
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hprod : Summable fun α : Fin n → ℕ => ∏ j : Fin n, (Real.exp (-β * h)) ^ α j := by
    induction n with
    | zero => exact (hasSum_fintype _).summable
    | succ n ih =>
        let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun α => (α 0, fun j => α j.succ)
            left_inv := fun ⟨a, β⟩ => by simp
            right_inv := fun α => by
              ext j; cases j using Fin.cases <;> simp }
        refine (e.summable_iff).mp ?_
        have hmul := (h1d.mul_of_nonneg ih (fun _ => by positivity)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity))
        refine hmul.congr fun ⟨a, β⟩ => ?_
        simp [e, Fin.prod_univ_succ]
  refine (hprod.mul_left (Real.exp (-β * h * ((n : ℝ) / 2)))).congr fun α => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold oscEigenval
  rw [show -β * (h * ((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2)) =
    -β * h * ((n : ℝ) / 2) + ∑ j : Fin n, (α j : ℝ) * (-β * h) by
      rw [← Finset.sum_mul]; ring,
    Real.exp_add, Real.exp_sum]
  congr 1; refine Finset.prod_congr rfl fun j _ => by rw [← Real.exp_nat_mul]

/-- The quantum harmonic-oscillator Gibbs operator `e^{-β ℏ H_osc}` defined spectrally
in the Hermite–Bargmann basis. -/
def oscGibbs (n : ℕ) (h β : ℝ) (hh : 0 < h) (hβ : 0 < β) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  diagOp (hermiteBasis n) (fun α => (Real.exp (-β * oscEigenval n h α) : ℂ))
    (summable_oscGibbs n hh hβ)

/-- **Exact trace-class property and partition function** of `e^{-β ℏ H_osc}`:
`Tr(e^{-β ℏ H_osc}) = (2 sinh(βℏ / 2))⁻ⁿ`. -/
theorem oscGibbs_traceClass_and_trace (n : ℕ) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) :
    IsTraceClass (oscGibbs n h β hh hβ) ∧
      opTrace (oscGibbs n h β hh hβ) = (((2 * Real.sinh (β * h / 2))⁻¹ ^ n : ℝ) : ℂ) := by
  refine ⟨diagOp_isTraceClass _ _ _, ?_⟩
  unfold oscGibbs
  rw [opTrace_diagOp, ← Complex.ofReal_tsum]
  congr 1
  have hfac : ∀ α : Fin n → ℕ, Real.exp (-β * oscEigenval n h α) =
      Real.exp (-β * h * ((n : ℝ) / 2)) * ∏ j : Fin n, (Real.exp (-β * h)) ^ α j := fun α => by
    unfold oscEigenval
    rw [show -β * (h * ((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2)) =
      -β * h * ((n : ℝ) / 2) + ∑ j : Fin n, (α j : ℝ) * (-β * h) by
        rw [← Finset.sum_mul]; ring,
      Real.exp_add, Real.exp_sum]
    congr 1; refine Finset.prod_congr rfl fun j _ => by rw [← Real.exp_nat_mul]
  simp_rw [hfac, tsum_mul_left]
  have hsum_prod : ∀ m : ℕ, ∑' α : Fin m → ℕ, ∏ j : Fin m, (Real.exp (-β * h)) ^ α j =
      (1 - Real.exp (-β * h))⁻¹ ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun α => (α 0, fun j => α j.succ)
            left_inv := fun ⟨a, β⟩ => by simp
            right_inv := fun α => by
              ext j; cases j using Fin.cases <;> simp }
        have h1d : Summable fun k : ℕ => (Real.exp (-β * h)) ^ k :=
          summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by nlinarith))
        have hm : Summable fun α : Fin m → ℕ => ∏ j : Fin m, (Real.exp (-β * h)) ^ α j := by
          have := summable_oscGibbs m hh hβ
          exact ((this.mul_left (Real.exp (β * h * ((m : ℝ) / 2))))).congr fun α => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            unfold oscEigenval
            rw [show -β * (h * ((∑ j : Fin m, (α j : ℝ)) + (m : ℝ) / 2)) =
              -β * h * ((m : ℝ) / 2) + ∑ j : Fin m, (α j : ℝ) * (-β * h) by
                rw [← Finset.sum_mul]; ring,
              Real.exp_add, ← mul_assoc, ← Real.exp_add,
              show β * h * ((m : ℝ) / 2) + -β * h * ((m : ℝ) / 2) = 0 by ring,
              Real.exp_zero, one_mul, Real.exp_sum]
            refine Finset.prod_congr rfl fun j _ => by rw [← Real.exp_nat_mul]
        rw [← e.tsum_eq]
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [← tsum_mul_tsum_of_summable_norm (h1d.norm) (hm.norm),
          tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by nlinarith)), ih, pow_succ, mul_comm]
  rw [hsum_prod n,
    show Real.exp (-β * h * ((n : ℝ) / 2)) = (Real.exp (-(β * h / 2))) ^ n by
      rw [← Real.exp_nat_mul]; congr 1; ring,
    ← mul_pow]
  congr 1
  rw [Real.sinh_eq]
  have h1 : Real.exp (β * h / 2) * Real.exp (-(β * h / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (β * h / 2) * Real.exp (-β * h) = Real.exp (-(β * h / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : 1 - Real.exp (-β * h) ≠ 0 := by
    have := Real.exp_lt_one_iff.mpr (by nlinarith : -β * h < 0); linarith
  have hsh : 2 * ((Real.exp (β * h / 2) - Real.exp (-(β * h / 2))) / 2) =
      Real.exp (β * h / 2) - Real.exp (-(β * h / 2)) := by ring
  rw [hsh]
  have hprod_eq : Real.exp (β * h / 2) * (1 - Real.exp (-β * h)) =
      Real.exp (β * h / 2) - Real.exp (-(β * h / 2)) := by
    rw [mul_sub, mul_one, h2]
  have hne2 : Real.exp (β * h / 2) - Real.exp (-(β * h / 2)) ≠ 0 := by
    rw [← hprod_eq]; exact mul_ne_zero (Real.exp_pos _).ne' hne
  rw [← hprod_eq, Real.exp_neg, mul_inv_rev]
  ring

/-- Exact classical Gaussian partition integral: `∫_{ℝ^{2n}} e^{-β H_cl(z)} dz = (2π / β)ⁿ`. -/
theorem classical_gibbs_integral (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ z : Rn n × Rn n, Real.exp (-β * harmOscCl n z) = (2 * Real.pi / β) ^ n := by
  have h1 : ∀ z : Rn n × Rn n, Real.exp (-β * harmOscCl n z) =
      Real.exp (-(β / 2) * ‖z.1‖ ^ 2) * Real.exp (-(β / 2) * ‖z.2‖ ^ 2) := fun z => by
    unfold harmOscCl; rw [← Real.exp_add]; congr 1; ring
  simp_rw [h1]
  have hprod_int : ∫ z : Rn n × Rn n,
      Real.exp (-(β / 2) * ‖z.1‖ ^ 2) * Real.exp (-(β / 2) * ‖z.2‖ ^ 2)
      ∂((volume : Measure (Rn n)).prod (volume : Measure (Rn n))) =
      (∫ x : Rn n, Real.exp (-(β / 2) * ‖x‖ ^ 2)) *
        (∫ y : Rn n, Real.exp (-(β / 2) * ‖y‖ ^ 2)) :=
    MeasureTheory.integral_prod_mul
      (f := fun x : Rn n => Real.exp (-(β / 2) * ‖x‖ ^ 2))
      (g := fun y : Rn n => Real.exp (-(β / 2) * ‖y‖ ^ 2))
  change ∫ z : Rn n × Rn n, Real.exp (-(β / 2) * ‖z.1‖ ^ 2) * Real.exp (-(β / 2) * ‖z.2‖ ^ 2)
      ∂((volume : Measure (Rn n)).prod (volume : Measure (Rn n))) = _
  rw [hprod_int]
  have hg : ∫ x : Rn n, Real.exp (-(β / 2) * ‖x‖ ^ 2) = (2 * Real.pi / β) ^ ((n : ℝ) / 2) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (fun x : Rn n => Real.exp (-(β / 2) * ‖x‖ ^ 2))
    simp only [MeasurableEquiv.coe_toLp] at hmp
    rw [← hmp]
    have hprod : (fun v : Fin n → ℝ => Real.exp (-(β / 2) * ‖WithLp.toLp 2 v‖ ^ 2)) =
        fun v : Fin n → ℝ => ∏ j : Fin n, Real.exp (-(β / 2) * v j ^ 2) := by
      funext v; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hprod]
    change ∫ v : Fin n → ℝ,
        ∏ j : Fin n, (fun (_ : Fin n) (x : ℝ) => Real.exp (-(β / 2) * x ^ 2)) j (v j)
        ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) = _
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-(β / 2) * x ^ 2))]
    simp_rw [integral_gaussian]
    rw [Finset.prod_const, Finset.card_fin,
      show Real.pi / (β / 2) = 2 * Real.pi / β by field_simp [hβ.ne'],
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hg, ← Real.rpow_add (by positivity),
    show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]

/-- **Thermal Gibbs Semiclassical Weyl Law**:
`(2πℏ)ⁿ Tr(e^{-β ℏ H_osc}) → ∫_{ℝ^{2n}} e^{-β H_cl}` as `ℏ → 0⁺`. -/
theorem weyl_gibbs_trace_limit (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun h : ℝ =>
      if hh : 0 < h then (2 * Real.pi * h) ^ n * (opTrace (oscGibbs n h β hh hβ)).re else 0)
      (𝓝[>] 0) (𝓝 (∫ z : Rn n × Rn n, Real.exp (-β * harmOscCl n z))) := by
  rw [classical_gibbs_integral n hβ]
  have hsinh_lim : Tendsto (fun u : ℝ => Real.sinh u / u) (𝓝[>] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at hd
    exact (hd.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).congr fun u => by
      simp [div_eq_inv_mul]
  have hratio : Tendsto (fun h : ℝ => (β * h / 2) / Real.sinh (β * h / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hlin : Tendsto (fun h : ℝ => β * h / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun h : ℝ => β * h / 2 :=
        (continuous_const.mul continuous_id).div_const 2
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun h : ℝ => Real.sinh (β * h / 2) / (β * h / 2)) (𝓝[>] 0) (𝓝 1) :=
      hsinh_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlin
        (by filter_upwards [self_mem_nhdsWithin] with h hh
            have hh' : 0 < h := hh
            change 0 < β * h / 2; positivity))
    simpa [inv_div] using hcomp.inv₀ one_ne_zero
  have hlim : Tendsto (fun h : ℝ =>
      ((2 * Real.pi / β) * ((β * h / 2) / Real.sinh (β * h / 2))) ^ n)
      (𝓝[>] 0) (𝓝 ((2 * Real.pi / β) ^ n)) := by
    simpa using (hratio.const_mul (2 * Real.pi / β)).pow n
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [dite_eq_left hh', (oscGibbs_traceClass_and_trace n hh' hβ).2, Complex.ofReal_re, ← mul_pow]
  congr 1
  have hs_ne : Real.sinh (β * h / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  field_simp [hβ.ne', hs_ne]

/-- **Theorem 4.4 (Semiclassical Weyl Law)** (`thm:q2-semiclassical-weyl-law`):
bundles (1) the `n`-dimensional Hermite–Bargmann eigenbasis of `harmOscHamiltonian n`,
(2) exact phase-space volume and eigenvalue-counting Weyl law,
(3) exact thermal Gibbs trace and semiclassical partition-function limit, and
(4) exact anti-Wick Weyl trace law `(2πℏ)ⁿ Tr(Op_ℏ^{AW}(a)) = ∫ a`. -/
theorem thm_semiclassical_weyl_law (n : ℕ) :
    (∀ α : Fin n → ℕ, ∃ hmem : hermiteBasis n α ∈ (harmOscHamiltonian n).domain,
      harmOscHamiltonian n ⟨hermiteBasis n α, hmem⟩ =
        (((∑ j : Fin n, (α j : ℝ)) + (n : ℝ) / 2 : ℝ) : ℂ) • hermiteBasis n α) ∧
    (∀ {E : ℝ}, 0 < E →
      volume {z : Rn n × Rn n | harmOscCl n z ≤ E} =
        ENNReal.ofReal ((2 * Real.pi * E) ^ n / (n.factorial : ℝ)) ∧
      Tendsto (fun h : ℝ => (2 * Real.pi * h) ^ n * (oscCount n h E : ℝ))
        (𝓝[>] 0) (𝓝 ((volume {z : Rn n × Rn n | harmOscCl n z ≤ E}).toReal))) ∧
    (∀ {β : ℝ} (hβ : 0 < β),
      (∀ {h : ℝ} (hh : 0 < h),
        IsTraceClass (oscGibbs n h β hh hβ) ∧
        opTrace (oscGibbs n h β hh hβ) = (((2 * Real.sinh (β * h / 2))⁻¹ ^ n : ℝ) : ℂ)) ∧
      Tendsto (fun h : ℝ =>
        if hh : 0 < h then (2 * Real.pi * h) ^ n * (opTrace (oscGibbs n h β hh hβ)).re else 0)
        (𝓝[>] 0) (𝓝 (∫ z : Rn n × Rn n, Real.exp (-β * harmOscCl n z)))) ∧
    (∀ (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
      {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M) (_ha_int : Integrable a volume),
      IsTraceClass (antiWickH n h hh a ha_cont hM ha_bd) ∧
      opTrace (antiWickH n h hh a ha_cont hM ha_bd) =
        (((2 * Real.pi * h)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z) :=
  ⟨fun α => by simpa [hermiteBasis_apply] using harmOscHamiltonian_hermiteVec n α,
   fun hE => ⟨volume_harmOsc_sublevel n hE.le, weyl_counting_harmOsc n hE⟩,
   fun hβ => ⟨fun hh => oscGibbs_traceClass_and_trace n hh hβ, weyl_gibbs_trace_limit n hβ⟩,
   fun h hh a ha_cont _ hM ha_bd ha_int =>
     let ⟨htc, _, htr⟩ := antiWickH_traceClass_and_trace n h hh a ha_cont hM ha_bd ha_int
     ⟨htc, htr⟩⟩

end BotgeQuantum2Lean.SpectralAsymptotics
