/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Magnetic.MagneticLaplacian
public import BotgeQuantum2Lean.Dynamics.TrotterHeatKernel

/-!
# Pointwise/Integrated Diamagnetic Inequalities and Magnetic Peierls–Trotter Domination

Proves the diamagnetic inequality and its semigroup counterpart:

* `diamagnetic_pointwise_reg`: for `ε > 0`,
  `|∂_j √(|f|² + ε²)| ≤ (|f| / √(|f|² + ε²)) ‖Π_j^A f‖` and `(∂_j √(|f|² + ε²))² ≤ ‖Π_j^A f‖²`.
* `diamagnetic_pointwise_norm`: at every point `f(x) ≠ 0`, `|∂_j ‖f‖(x)| ≤ ‖Π_j^A f(x)‖`.
* `diamagnetic_integrated_reg`: `∫ ∑_j (∂_j √(|f|² + ε²))² dx ≤ magneticEnergy A f`.
* `diamagnetic_ground_state_lower_bound`: for any differentiable real `u` with `u² = ‖f‖²`,
  adding a magnetic field never lowers the Schrödinger energy `⟨u, (-Δ + V) u⟩ ≤ ⟨f, (H_A + V) f⟩`.
* `peierlsHeatStep_norm_le` and `peierlsTrotter_iter_domination`: exact pointwise domination
  `‖(e^{-t V} P_t^Φ)^m ψ(x)‖ ≤ (e^{-t V} e^{t Δ})^m ‖ψ‖(x)` for arbitrary Peierls phases `Φ`.
* `thm_magnetic_diamagnetic`: capstone theorem (`thm:q3-magnetic-diamagnetic`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.Magnetic

/-- Smoothly regularized modulus `f_ε(x) = √(‖f(x)‖² + ε²)` removing the zero-set singularity. -/
def regModulus {n : ℕ} (ε : ℝ) (f : Rn n → ℂ) (x : Rn n) : ℝ :=
  Real.sqrt (‖f x‖ ^ 2 + ε ^ 2)

/-- Single Peierls-phase magnetic heat-kernel step
`(P_t^Φ ψ)(x) = ∫ e^{i Φ(x, y)} K_t(x - y) ψ(y) dy`. -/
def peierlsHeatStep (n : ℕ) (t : ℝ) (Φ : Rn n → Rn n → ℝ) (ψ : Rn n → ℂ) (x : Rn n) : ℂ :=
  ∫ y : Rn n,
    Complex.exp (Complex.I * (Φ x y : ℂ)) * ((heatKernel n t (x - y) : ℝ) : ℂ) * ψ y

/-- Single free real heat-kernel step `(e^{t Δ} g)(x) = ∫ K_t(x - y) g(y) dy`. -/
def freeHeatStep (n : ℕ) (t : ℝ) (g : Rn n → ℝ) (x : Rn n) : ℝ :=
  ∫ y : Rn n, heatKernel n t (x - y) * g y

/-- Single magnetic Peierls–Trotter step `e^{-t V(x)} (P_t^Φ ψ)(x)`. -/
def peierlsTrotterStep (n : ℕ) (t : ℝ) (Φ : Rn n → Rn n → ℝ) (V : Rn n → ℝ)
    (ψ : Rn n → ℂ) (x : Rn n) : ℂ :=
  (Real.exp (-t * V x) : ℂ) * peierlsHeatStep n t Φ ψ x

/-- Single free Trotter step `e^{-t V(x)} (e^{t Δ} g)(x)`. -/
def freeTrotterStep (n : ℕ) (t : ℝ) (V : Rn n → ℝ) (g : Rn n → ℝ) (x : Rn n) : ℝ :=
  Real.exp (-t * V x) * freeHeatStep n t g x

/-- Key magnetic reality cancellation:
`Re(conj(f x) * ∂_j f(x)) = Re(conj(f x) * (i Π_j^A f(x)))`. -/
private theorem re_conj_fderiv_eq_magnetic {n : ℕ} (A : Rn n → Rn n) (j : Fin n)
    (f : Rn n → ℂ) (x : Rn n) :
    (starRingEnd ℂ (f x) * fderiv ℝ f x (stdBasisVec n j)).re =
      (starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re := by
  have hmul : Complex.I * magneticMom A j f x =
      fderiv ℝ f x (stdBasisVec n j) - Complex.I * ((A x j : ℂ) * f x) := by
    unfold magneticMom
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * (-Complex.I * fderiv ℝ f x (stdBasisVec n j) - (A x j : ℂ) * f x)
        = -(Complex.I * Complex.I) * fderiv ℝ f x (stdBasisVec n j) -
            Complex.I * ((A x j : ℂ) * f x) := by ring
      _ = _ := by rw [hII]; ring
  rw [hmul, mul_sub, Complex.sub_re]
  have hzero : (starRingEnd ℂ (f x) * (Complex.I * ((A x j : ℂ) * f x))).re = 0 := by
    have heq : starRingEnd ℂ (f x) * (Complex.I * ((A x j : ℂ) * f x)) =
        Complex.I * ((A x j * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      have hfc : starRingEnd ℂ (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc starRingEnd ℂ (f x) * (Complex.I * ((A x j : ℂ) * f x))
          = Complex.I * ((A x j : ℂ) * (starRingEnd ℂ (f x) * f x)) := by ring
        _ = Complex.I * ((A x j * ‖f x‖ ^ 2 : ℝ) : ℂ) := by rw [hfc]; push_cast; ring
    rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hzero, sub_zero]

/-- Derivative of `y ↦ ‖f y‖²` along direction `e` equals `2 Re(conj(f x) * ∂_e f(x))`. -/
private theorem hasFDerivAt_norm_sq_complex {n : ℕ} {f : Rn n → ℂ} {x : Rn n}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y : Rn n => ‖f y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (f x)).comp (fderiv ℝ f x))) x := by
  have heq : (fun y : Rn n => ‖f y‖ ^ 2) = fun y => ⟪f y, f y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq (f y)).symm
  rw [heq]
  have hd := hf.hasFDerivAt.inner ℝ hf.hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  change ⟪f x, fderiv ℝ f x v⟫_ℝ + ⟪fderiv ℝ f x v, f x⟫_ℝ = 2 * ⟪f x, fderiv ℝ f x v⟫_ℝ
  rw [real_inner_comm (fderiv ℝ f x v) (f x), two_mul]

/-- Exact derivative of the regularized modulus `√(‖f‖² + ε²)`. -/
theorem fderiv_regModulus {n : ℕ} {ε : ℝ} (hε : 0 < ε) {f : Rn n → ℂ} {x : Rn n}
    (j : Fin n) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (regModulus ε f) x (stdBasisVec n j) =
      (starRingEnd ℂ (f x) * fderiv ℝ f x (stdBasisVec n j)).re / regModulus ε f x := by
  have hpos : 0 < ‖f x‖ ^ 2 + ε ^ 2 := by positivity
  have hsq : HasFDerivAt (fun y => ‖f y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (f x)).comp (fderiv ℝ f x))) x := by
    have hadd := (hasFDerivAt_norm_sq_complex hf).add (hasFDerivAt_const (ε ^ 2) x)
    refine hadd.congr_fderiv ?_
    ext v; simp
  have hsqrt : HasFDerivAt (regModulus ε f)
      (((2 * Real.sqrt (‖f x‖ ^ 2 + ε ^ 2))⁻¹) •
        ((2 : ℝ) • ((innerSL ℝ (f x)).comp (fderiv ℝ f x)))) x := by
    have h := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq
    refine h.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  rw [hsqrt.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, regModulus]
  have hre : ⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℝ =
      (starRingEnd ℂ (f x) * fderiv ℝ f x (stdBasisVec n j)).re := by
    change (⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℂ).re = _
    rw [RCLike.inner_apply, mul_comm]
  rw [hre]
  have hsr : Real.sqrt (‖f x‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsr]

/-- **Sharp pointwise regularized diamagnetic inequality**:
`|∂_j √(‖f‖² + ε²)| ≤ (‖f‖ / √(‖f‖² + ε²)) ‖Π_j^A f‖ ≤ ‖Π_j^A f‖`. -/
theorem diamagnetic_pointwise_reg {n : ℕ} (A : Rn n → Rn n) {ε : ℝ} (hε : 0 < ε)
    (j : Fin n) (f : Rn n → ℂ) (x : Rn n) (hf : DifferentiableAt ℝ f x) :
    |fderiv ℝ (regModulus ε f) x (stdBasisVec n j)| ≤
      (‖f x‖ / regModulus ε f x) * ‖magneticMom A j f x‖ ∧
    (fderiv ℝ (regModulus ε f) x (stdBasisVec n j)) ^ 2 ≤ ‖magneticMom A j f x‖ ^ 2 := by
  have hpos : 0 < regModulus ε f x :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hfrac_le : ‖f x‖ / regModulus ε f x ≤ 1 := by
    rw [div_le_one hpos]
    calc ‖f x‖ = Real.sqrt (‖f x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖f x‖ ^ 2 + ε ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have habs : |fderiv ℝ (regModulus ε f) x (stdBasisVec n j)| ≤
      (‖f x‖ / regModulus ε f x) * ‖magneticMom A j f x‖ := by
    rw [fderiv_regModulus hε j hf, abs_div, abs_of_pos hpos, re_conj_fderiv_eq_magnetic A j f x]
    calc |(starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re| / regModulus ε f x
        ≤ ‖starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)‖ / regModulus ε f x :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpos.le
      _ = (‖f x‖ * ‖magneticMom A j f x‖) / regModulus ε f x := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
      _ = (‖f x‖ / regModulus ε f x) * ‖magneticMom A j f x‖ := by ring
  refine ⟨habs, ?_⟩
  have hle : |fderiv ℝ (regModulus ε f) x (stdBasisVec n j)| ≤ ‖magneticMom A j f x‖ :=
    habs.trans (mul_le_of_le_one_left (norm_nonneg _) hfrac_le)
  have hsq : |fderiv ℝ (regModulus ε f) x (stdBasisVec n j)| ^ 2 ≤ ‖magneticMom A j f x‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hle 2
  simpa [sq_abs] using hsq

/-- **Classical pointwise diamagnetic inequality** at every nonvanishing point `f(x) ≠ 0`:
`|∂_j ‖f‖(x)| ≤ ‖Π_j^A f(x)‖`. -/
theorem diamagnetic_pointwise_norm {n : ℕ} (A : Rn n → Rn n)
    (j : Fin n) (f : Rn n → ℂ) (x : Rn n) (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    |fderiv ℝ (fun y => ‖f y‖) x (stdBasisVec n j)| ≤ ‖magneticMom A j f x‖ := by
  have hpos : 0 < ‖f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt : HasFDerivAt (fun y => ‖f y‖)
      (((2 * ‖f x‖)⁻¹) • ((2 : ℝ) • ((innerSL ℝ (f x)).comp (fderiv ℝ f x)))) x := by
    have h := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_sq_complex hf)
    have h' : HasFDerivAt (fun y => ‖f y‖)
        ((1 / (2 * Real.sqrt (‖f x‖ ^ 2))) •
          ((2 : ℝ) • ((innerSL ℝ (f x)).comp (fderiv ℝ f x)))) x := by
      convert h using 1
      ext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    refine h'.congr_fderiv ?_
    ext v; simp [Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
  rw [hsqrt.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hre : ⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℝ =
      (starRingEnd ℂ (f x) * fderiv ℝ f x (stdBasisVec n j)).re := by
    change (⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℂ).re = _
    rw [RCLike.inner_apply, mul_comm]
  have hsimp : (2 * ‖f x‖)⁻¹ * (2 * ⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℝ) =
      (starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re / ‖f x‖ := by
    rw [hre, re_conj_fderiv_eq_magnetic A j f x]
    have hne : ‖f x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    field_simp [hne]
  rw [hsimp, abs_div, abs_of_pos (norm_pos_iff.mpr hx)]
  calc |(starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re| / ‖f x‖
      ≤ ‖starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)‖ / ‖f x‖ :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
    _ = (‖f x‖ * ‖magneticMom A j f x‖) / ‖f x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
    _ = ‖magneticMom A j f x‖ := mul_div_cancel_left₀ _ (norm_pos_iff.mpr hx).ne'

/-- **Integrated regularized diamagnetic inequality**:
`∫ ∑_j (∂_j √(‖f‖² + ε²))² dx ≤ ∫ ∑_j ‖Π_j^A f‖² dx = magneticEnergy A f`. -/
theorem diamagnetic_integrated_reg {n : ℕ} (A : Rn n → Rn n) {ε : ℝ} (hε : 0 < ε)
    (f : Rn n → ℂ) (hf : Differentiable ℝ f)
    (hint_reg : Integrable (fun x : Rn n =>
      ∑ j : Fin n, (fderiv ℝ (regModulus ε f) x (stdBasisVec n j)) ^ 2) volume)
    (hint_mag : Integrable (fun x : Rn n => ∑ j : Fin n, ‖magneticMom A j f x‖ ^ 2) volume) :
    ∫ x : Rn n, ∑ j : Fin n, (fderiv ℝ (regModulus ε f) x (stdBasisVec n j)) ^ 2 ≤
      magneticEnergy A f :=
  integral_mono hint_reg hint_mag fun x =>
    Finset.sum_le_sum fun j _ => (diamagnetic_pointwise_reg A hε j f x (hf x)).2

/-- **Diamagnetic energy lower bound** for any differentiable real amplitude `u` with
`u(x)² = ‖f(x)‖²` and any real potential `V`: adding a magnetic vector potential never lowers
the Schrödinger quadratic-form energy. -/
theorem diamagnetic_ground_state_lower_bound {n : ℕ} (A : Rn n → Rn n) (V : Rn n → ℝ)
    (f : Rn n → ℂ) (u : Rn n → ℝ) (hf : Differentiable ℝ f) (hu : Differentiable ℝ u)
    (hsq : ∀ x : Rn n, (u x) ^ 2 = ‖f x‖ ^ 2)
    (hint_u : Integrable (fun x : Rn n =>
      ∑ j : Fin n, (fderiv ℝ u x (stdBasisVec n j)) ^ 2) volume)
    (hint_mag : Integrable (fun x : Rn n => ∑ j : Fin n, ‖magneticMom A j f x‖ ^ 2) volume) :
    (∫ x : Rn n, ∑ j : Fin n, (fderiv ℝ u x (stdBasisVec n j)) ^ 2) +
        ∫ x : Rn n, V x * (u x) ^ 2 ≤
      magneticEnergy A f + ∫ x : Rn n, V x * ‖f x‖ ^ 2 := by
  have hpot : (∫ x : Rn n, V x * (u x) ^ 2) = ∫ x : Rn n, V x * ‖f x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hsq x])
  have hpt : ∀ (x : Rn n) (j : Fin n),
      (fderiv ℝ u x (stdBasisVec n j)) ^ 2 ≤ ‖magneticMom A j f x‖ ^ 2 := fun x j => by
    by_cases hux : u x = 0
    · by_cases hfx : f x = 0
      · have h0_u : HasDerivAt (fun t : ℝ => u (x + t • stdBasisVec n j))
            (fderiv ℝ u x (stdBasisVec n j)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => x + t • stdBasisVec n j) (stdBasisVec n j) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasisVec n j)).const_add x
            simpa using this
          have hu0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • stdBasisVec n j) := by
            simpa using (hu x).hasFDerivAt
          exact hu0.comp_hasDerivAt 0 hl
        have h0_f : HasDerivAt (fun t : ℝ => f (x + t • stdBasisVec n j))
            (fderiv ℝ f x (stdBasisVec n j)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => x + t • stdBasisVec n j) (stdBasisVec n j) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasisVec n j)).const_add x
            simpa using this
          have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • stdBasisVec n j) := by
            simpa using (hf x).hasFDerivAt
          exact hf0.comp_hasDerivAt 0 hl
        have hlim_u : Tendsto (fun t : ℝ => |u (x + t • stdBasisVec n j)| / |t|) (𝓝[≠] 0)
            (𝓝 |fderiv ℝ u x (stdBasisVec n j)|) := by
          refine (h0_u.tendsto_slope_zero.norm).congr fun t => ?_
          simp [hux, Real.norm_eq_abs, div_eq_inv_mul]
        have hlim_f : Tendsto (fun t : ℝ => ‖f (x + t • stdBasisVec n j)‖ / |t|) (𝓝[≠] 0)
            (𝓝 ‖fderiv ℝ f x (stdBasisVec n j)‖) := by
          refine (h0_f.tendsto_slope_zero.norm).congr fun t => ?_
          simp [hfx, Real.norm_eq_abs, div_eq_inv_mul]
        have heq_quot : ∀ t : ℝ, |u (x + t • stdBasisVec n j)| / |t| =
            ‖f (x + t • stdBasisVec n j)‖ / |t| := fun t => by
          congr 1
          calc |u (x + t • stdBasisVec n j)|
              = Real.sqrt ((u (x + t • stdBasisVec n j)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ = Real.sqrt (‖f (x + t • stdBasisVec n j)‖ ^ 2) := by rw [hsq _]
            _ = ‖f (x + t • stdBasisVec n j)‖ := Real.sqrt_sq (norm_nonneg _)
        have heq_val : |fderiv ℝ u x (stdBasisVec n j)| = ‖fderiv ℝ f x (stdBasisVec n j)‖ :=
          tendsto_nhds_unique hlim_u (hlim_f.congr fun t => (heq_quot t).symm)
        have hmag_eq : ‖magneticMom A j f x‖ = ‖fderiv ℝ f x (stdBasisVec n j)‖ := by
          simp [magneticMom, hfx]
        have hsq_eq : |fderiv ℝ u x (stdBasisVec n j)| ^ 2 = ‖magneticMom A j f x‖ ^ 2 := by
          rw [heq_val, hmag_eq]
        simpa [sq_abs] using hsq_eq.le
      · exfalso
        have h0 := hsq x
        rw [hux, zero_pow (by norm_num)] at h0
        exact hfx (norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm))
    · have hfx : f x ≠ 0 := by
        intro h0
        have := hsq x
        rw [h0, norm_zero, zero_pow (by norm_num)] at this
        exact hux (sq_eq_zero_iff.mp this)
      have hderiv_eq : fderiv ℝ u x (stdBasisVec n j) =
          (starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re / u x := by
        have h1 : fderiv ℝ (fun y => (u y) ^ 2) x (stdBasisVec n j) =
            2 * u x * fderiv ℝ u x (stdBasisVec n j) := by
          have hd := (hu x).hasFDerivAt.pow 2
          rw [hd.fderiv]; simp [pow_one]
        have h2 : fderiv ℝ (fun y => ‖f y‖ ^ 2) x (stdBasisVec n j) =
            2 * (starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re := by
          rw [(hasFDerivAt_norm_sq_complex (hf x)).fderiv]
          simp only [smul_apply, ContinuousLinearMap.comp_apply,
            innerSL_apply_apply, smul_eq_mul]
          congr 1
          change (⟪f x, fderiv ℝ f x (stdBasisVec n j)⟫_ℂ).re = _
          rw [RCLike.inner_apply, mul_comm, re_conj_fderiv_eq_magnetic A j f x]
        have heq : fderiv ℝ (fun y => (u y) ^ 2) x (stdBasisVec n j) =
            fderiv ℝ (fun y => ‖f y‖ ^ 2) x (stdBasisVec n j) := by
          rw [show (fun y => (u y) ^ 2) = fun y => ‖f y‖ ^ 2 from funext hsq]
        have hlin : u x * fderiv ℝ u x (stdBasisVec n j) =
            (starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re := by linarith
        exact eq_div_of_mul_eq hux (by linarith)
      have habs : |fderiv ℝ u x (stdBasisVec n j)| ≤ ‖magneticMom A j f x‖ := by
        rw [hderiv_eq, abs_div]
        have hu_abs : |u x| = ‖f x‖ := by
          calc |u x| = Real.sqrt ((u x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ = Real.sqrt (‖f x‖ ^ 2) := by rw [hsq x]
            _ = ‖f x‖ := Real.sqrt_sq (norm_nonneg _)
        rw [hu_abs]
        calc |(starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)).re| / ‖f x‖
            ≤ ‖starRingEnd ℂ (f x) * (Complex.I * magneticMom A j f x)‖ / ‖f x‖ :=
              div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
          _ = (‖f x‖ * ‖magneticMom A j f x‖) / ‖f x‖ := by
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
          _ = ‖magneticMom A j f x‖ := mul_div_cancel_left₀ _ (norm_pos_iff.mpr hfx).ne'
      have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hs
  rw [hpot]
  have hkin := integral_mono hint_u hint_mag fun x => Finset.sum_le_sum fun j _ => hpt x j
  change (∫ x : Rn n, ∑ j : Fin n, (fderiv ℝ u x (stdBasisVec n j)) ^ 2) +
      ∫ x : Rn n, V x * ‖f x‖ ^ 2 ≤
    (∫ x : Rn n, ∑ j : Fin n, ‖magneticMom A j f x‖ ^ 2) +
      ∫ x : Rn n, V x * ‖f x‖ ^ 2
  exact add_le_add hkin le_rfl

/-- Single-step **Peierls–heat kernel domination**:
`‖(P_t^Φ ψ)(x)‖ ≤ (e^{t Δ} ‖ψ‖)(x)` for every `t > 0` and real Peierls phase `Φ`. -/
theorem peierlsHeatStep_norm_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    (Φ : Rn n → Rn n → ℝ) (ψ : Rn n → ℂ) (x : Rn n)
    (_hint : Integrable (fun y : Rn n => heatKernel n t (x - y) * ‖ψ y‖) volume) :
    ‖peierlsHeatStep n t Φ ψ x‖ ≤ freeHeatStep n t (fun y => ‖ψ y‖) x := by
  unfold peierlsHeatStep freeHeatStep
  calc ‖∫ y : Rn n,
          Complex.exp (Complex.I * (Φ x y : ℂ)) * ((heatKernel n t (x - y) : ℝ) : ℂ) * ψ y‖
      ≤ ∫ y : Rn n,
          ‖Complex.exp (Complex.I * (Φ x y : ℂ)) * ((heatKernel n t (x - y) : ℝ) : ℂ) * ψ y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : Rn n, heatKernel n t (x - y) * ‖ψ y‖ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_exp,
          show (Complex.I * (Φ x y : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos n ht (x - y)).le]
    _ = ∫ y : Rn n, heatKernel n t (x - y) * ‖ψ y‖ := rfl

/-- Single-step Peierls–Trotter domination preserving nonnegativity and boundedness. -/
theorem peierlsTrotterStep_norm_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    (Φ : Rn n → Rn n → ℝ) (V : Rn n → ℝ) (ψ : Rn n → ℂ) (g : Rn n → ℝ) (x : Rn n)
    (hdom : ∀ y : Rn n, ‖ψ y‖ ≤ g y)
    (hint_g : Integrable (fun y : Rn n => heatKernel n t (x - y) * g y) volume)
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (_hΦ_meas : AEStronglyMeasurable (fun y => Φ x y) volume) :
    ‖peierlsTrotterStep n t Φ V ψ x‖ ≤ freeTrotterStep n t V g x := by
  have hint_ψ : Integrable (fun y : Rn n => heatKernel n t (x - y) * ‖ψ y‖) volume := by
    refine hint_g.mono' ?_ (Eventually.of_forall fun y => ?_)
    · have hk : Continuous (fun y : Rn n => heatKernel n t (x - y)) := by
        unfold heatKernel
        exact continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _))
      exact hk.aestronglyMeasurable.mul hψ_meas.norm
    · rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos n ht _).le (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hdom y) (heatKernel_pos n ht _).le
  have hfree_le : freeHeatStep n t (fun y => ‖ψ y‖) x ≤ freeHeatStep n t g x :=
    integral_mono hint_ψ hint_g fun y =>
      mul_le_mul_of_nonneg_left (hdom y) (heatKernel_pos n ht _).le
  unfold peierlsTrotterStep freeTrotterStep
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    ((peierlsHeatStep_norm_le n ht Φ ψ x hint_ψ).trans hfree_le) (Real.exp_pos _).le

/-- Shifted heat kernel `y ↦ K_t(x - y)` is integrable with exact unit mass `1`. -/
private theorem heatKernel_shifted_integrable (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Rn n) :
    Integrable (fun y : Rn n => heatKernel n t (x - y)) volume ∧
    ∫ y : Rn n, heatKernel n t (x - y) = 1 := by
  have hk0 : Integrable (heatKernel n t) volume := by
    by_contra h
    have h1 := heatKernel_integral_eq_one n ht
    rw [integral_undef h] at h1
    norm_num at h1
  refine ⟨hk0.comp_sub_left x, ?_⟩
  rw [MeasureTheory.integral_sub_left_eq_self (heatKernel n t) volume x]
  exact heatKernel_integral_eq_one n ht

/-- Single inductive step for `peierlsTrotter_iter_domination`. -/
private theorem peierlsTrotterStep_preserves (n : ℕ) {t : ℝ} (ht : 0 < t)
    (Φ : Rn n → Rn n → ℝ) (V : Rn n → ℝ) {V₀ C : ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (hV_meas : Measurable V) (hV_lb : ∀ x : Rn n, -V₀ ≤ V x)
    (u : Rn n → ℂ) (g : Rn n → ℝ) (hm_c : Measurable u) (hm_r : Measurable g)
    (hdom : ∀ x, ‖u x‖ ≤ g x) (hnn : ∀ x, 0 ≤ g x) (hbd : ∀ x, g x ≤ C) :
    Measurable (peierlsTrotterStep n t Φ V u) ∧
    Measurable (freeTrotterStep n t V g) ∧
    (∀ x, ‖peierlsTrotterStep n t Φ V u x‖ ≤ freeTrotterStep n t V g x) ∧
    (∀ x, 0 ≤ freeTrotterStep n t V g x) ∧
    (∀ x, freeTrotterStep n t V g x ≤ Real.exp (t * V₀) * C) := by
  have hk_joint : Measurable (fun p : Rn n × Rn n => heatKernel n t (p.1 - p.2)) := by
    unfold heatKernel
    exact (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _))).measurable
  have hmc_next : Measurable (peierlsTrotterStep n t Φ V u) := by
    have hker_s : StronglyMeasurable (fun p : Rn n × Rn n =>
        Complex.exp (Complex.I * (Φ p.1 p.2 : ℂ)) *
          ((heatKernel n t (p.1 - p.2) : ℝ) : ℂ) * u p.2) :=
      (((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hΦ_meas))).mul
        (Complex.continuous_ofReal.measurable.comp hk_joint)).mul
        (hm_c.comp measurable_snd)).stronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas))).mul
      hker_s.integral_prod_right'.measurable
  have hmr_next : Measurable (freeTrotterStep n t V g) := by
    have hker_s : StronglyMeasurable (fun p : Rn n × Rn n =>
        heatKernel n t (p.1 - p.2) * g p.2) :=
      (hk_joint.mul (hm_r.comp measurable_snd)).stronglyMeasurable
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas)).mul
      hker_s.integral_prod_right'.measurable
  have hint_g : ∀ x : Rn n, Integrable (fun y : Rn n => heatKernel n t (x - y) * g y) volume :=
    fun x => ((heatKernel_shifted_integrable n ht x).1.mul_const C).mono'
      (((continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _))).measurable.mul
        hm_r).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos n ht _).le (hnn y))]
        exact mul_le_mul_of_nonneg_left (hbd y) (heatKernel_pos n ht _).le)
  refine ⟨hmc_next, hmr_next, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact peierlsTrotterStep_norm_le n ht Φ V u g x hdom (hint_g x)
      hm_c.aestronglyMeasurable
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun y => mul_nonneg (heatKernel_pos n ht _).le (hnn y))
  · have hfree_bd : freeHeatStep n t g x ≤ C := by
      calc freeHeatStep n t g x
          ≤ ∫ y : Rn n, heatKernel n t (x - y) * C :=
            integral_mono (hint_g x) ((heatKernel_shifted_integrable n ht x).1.mul_const C) fun y =>
              mul_le_mul_of_nonneg_left (hbd y) (heatKernel_pos n ht _).le
        _ = (∫ y : Rn n, heatKernel n t (x - y)) * C := integral_mul_const _ _
        _ = C := by rw [(heatKernel_shifted_integrable n ht x).2, one_mul]
    have hexp_bd : Real.exp (-t * V x) ≤ Real.exp (t * V₀) :=
      Real.exp_le_exp.mpr (by nlinarith [hV_lb x])
    exact mul_le_mul hexp_bd hfree_bd
      (integral_nonneg fun y => mul_nonneg (heatKernel_pos n ht _).le (hnn y))
      (Real.exp_pos _).le

/-- **`m`-step magnetic Peierls–Trotter heat-kernel domination** by induction on `m : ℕ`:
for any bounded measurable initial state `ψ`, any measurable Peierls phase `Φ`, and any
measurable potential `V` bounded below (`V x ≥ -V₀`),
`‖((e^{-t V} P_t^Φ)^m ψ)(x)‖ ≤ ((e^{-t V} e^{t Δ})^m ‖ψ‖)(x)` for every `x ∈ ℝⁿ`. -/
theorem peierlsTrotter_iter_domination (n : ℕ) {t : ℝ} (ht : 0 < t)
    (Φ : Rn n → Rn n → ℝ) (V : Rn n → ℝ) {V₀ : ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (hV_meas : Measurable V) (hV_lb : ∀ x : Rn n, -V₀ ≤ V x)
    (ψ : Rn n → ℂ) (hψ_meas : Measurable ψ) {M : ℝ} (hM : 0 ≤ M) (hψ_bd : ∀ x, ‖ψ x‖ ≤ M) :
    ∀ (m : ℕ),
      (Measurable ((peierlsTrotterStep n t Φ V)^[m] ψ)) ∧
      (Measurable ((freeTrotterStep n t V)^[m] (fun y => ‖ψ y‖))) ∧
      (∀ x : Rn n, ‖(peierlsTrotterStep n t Φ V)^[m] ψ x‖ ≤
        (freeTrotterStep n t V)^[m] (fun y => ‖ψ y‖) x) ∧
      (∀ x : Rn n, 0 ≤ (freeTrotterStep n t V)^[m] (fun y => ‖ψ y‖) x) ∧
      (∀ x : Rn n, (freeTrotterStep n t V)^[m] (fun y => ‖ψ y‖) x ≤
        Real.exp ((m : ℝ) * t * V₀) * M) := by
  have _ := hM
  intro m
  induction m with
  | zero =>
    refine ⟨hψ_meas, hψ_meas.norm, fun x => le_rfl, fun x => norm_nonneg _, fun x => ?_⟩
    simp [hψ_bd x]
  | succ m ih =>
    obtain ⟨hm_c, hm_r, hdom, hnn, hbd⟩ := ih
    have hstep := peierlsTrotterStep_preserves n ht Φ V hΦ_meas hV_meas hV_lb
      ((peierlsTrotterStep n t Φ V)^[m] ψ) ((freeTrotterStep n t V)^[m] (fun y => ‖ψ y‖))
      hm_c hm_r hdom hnn hbd
    rw [Function.iterate_succ_apply' _ m ψ, Function.iterate_succ_apply' _ m (fun y => ‖ψ y‖)]
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, fun x => ?_⟩
    refine (hstep.2.2.2.2 x).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring

/-- **Theorem 3.1 (`thm:q3-magnetic-diamagnetic`)**:
Bundles `U(1)` gauge covariance and curvature invariance, canonical magnetic commutator
`[Π_j^A, Π_k^A] f = i B_{jk} f`, the Aharonov–Bohm flat solenoid with exact flux `Φ`,
pointwise and integrated regularized diamagnetic inequalities, and single-step Peierls–Trotter
heat-kernel domination. -/
theorem thm_magnetic_diamagnetic {n : ℕ} :
    (∀ (A : Rn n → Rn n) (φ : Rn n → ℝ) (j : Fin n) (f : Rn n → ℂ) (x : Rn n),
      DifferentiableAt ℝ φ x → DifferentiableAt ℝ f x →
        magneticMom (gaugeShift A φ) j (gaugeTransform φ f) x =
          Complex.exp (Complex.I * (φ x : ℂ)) * magneticMom A j f x) ∧
    (∀ (A : Rn n → Rn n) (φ : Rn n → ℝ) (j k : Fin n) (x : Rn n),
      DifferentiableAt ℝ A x → ContDiffAt ℝ 2 φ x →
        magneticField (gaugeShift A φ) j k x = magneticField A j k x) ∧
    (∀ (A : Rn n → Rn n) (j k : Fin n) (f : Rn n → ℂ) (x : Rn n),
      DifferentiableAt ℝ A x → ContDiffAt ℝ 2 f x →
        magneticMom A j (magneticMom A k f) x - magneticMom A k (magneticMom A j f) x =
          Complex.I * (magneticField A j k x : ℂ) * f x) ∧
    (∀ (Φ : ℝ) (R : ℝ), 0 < R →
      (∀ x : Rn 2, x ≠ 0 → magneticField (abPotential Φ) 0 1 x = 0) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪abPotential Φ (abCircle R θ), abCircleDeriv R θ⟫_ℝ = Φ) ∧
    (∀ (A : Rn n → Rn n) (ε : ℝ), 0 < ε →
      ∀ (f : Rn n → ℂ), Differentiable ℝ f →
      Integrable (fun x : Rn n =>
        ∑ j : Fin n, (fderiv ℝ (regModulus ε f) x (stdBasisVec n j)) ^ 2) volume →
      Integrable (fun x : Rn n => ∑ j : Fin n, ‖magneticMom A j f x‖ ^ 2) volume →
        ∫ x : Rn n, ∑ j : Fin n, (fderiv ℝ (regModulus ε f) x (stdBasisVec n j)) ^ 2 ≤
          magneticEnergy A f) ∧
    (∀ (t : ℝ), 0 < t → ∀ (Φ : Rn n → Rn n → ℝ) (V : Rn n → ℝ)
      (ψ : Rn n → ℂ) (g : Rn n → ℝ) (x : Rn n),
      (∀ y, ‖ψ y‖ ≤ g y) →
      Integrable (fun y : Rn n => heatKernel n t (x - y) * g y) volume →
      AEStronglyMeasurable ψ volume →
      AEStronglyMeasurable (fun y => Φ x y) volume →
        ‖peierlsTrotterStep n t Φ V ψ x‖ ≤ freeTrotterStep n t V g x) :=
  ⟨fun A φ j f x hφ hf => magneticMom_gauge_covariant A φ j f x hφ hf,
   fun A φ j k x hA hφ => magneticField_gauge_invariant A φ j k x hA hφ,
   fun A j k f x hA hf => magneticMom_commutator A j k f x hA hf,
   fun Φ _ hR => ⟨fun x hx => aharonov_bohm_flat Φ x hx, aharonov_bohm_circulation Φ hR⟩,
   fun A _ hε f hf hr hm => diamagnetic_integrated_reg A hε f hf hr hm,
   fun _ ht Φ V ψ g x hdom hg hψ hΦ => peierlsTrotterStep_norm_le n ht Φ V ψ g x hdom hg hψ hΦ⟩

end BotgeQuantum3Lean.Magnetic
