/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.StoneVonNeumann

/-!
# Cross-Wigner Transform, Moyal Orthogonality, and Phase-Space Marginals

Defines the cross-Wigner integral transform on `L²(V)`:
`W(ψ, φ)(x, ξ) = (2π)^{-n} ∫_V e^{-i ⟪y, ξ⟫} ψ(x + y/2) conj(φ(x - y/2)) dy`,
and establishes:

* `wignerTransform_norm_le`: uniform uncertainty bound `‖W(ψ, φ)(z)‖ ≤ π^{-n} ‖ψ‖ ‖φ‖`.
* `continuous_wignerTransform`: continuity on phase space `V × V`.
* `wignerTransform_star`: Hermitian symmetry `conj W(ψ, φ) = W(φ, ψ)` (hence `W(ψ, ψ)` is real).
* `wignerTransform_schrodingerOp`: translation covariance `W(W(a)ψ, W(a)φ)(z) = W(ψ, φ)(z - a)`.
* `wignerTransform_gaussGround`: Gaussian ground-state Wigner function `π^{-n} e^{-(‖x‖² + ‖ξ‖²)}`.
* `wignerTransform_moyal`: exact Moyal orthogonality for all `ψ₁, φ₁, ψ₂, φ₂ ∈ L²(V)`.
* `wignerTransform_sympFourier_schwartz`: symplectic Fourier duality with Weyl matrix coeffs.
* `wignerTransform_physFourier`: Fourier covariance `W(ℱ ψ, ℱ φ)(x, ξ) = W(ψ, φ)(-ξ, x)`.
* `wignerTransform_marginal_pos`, `wignerTransform_marginal_mom`, `wignerTransform_integral_eq`:
  exact position, momentum, and total probability marginals on Schwartz states.
* `thm_wigner_moyal`: bundled theorem mapped to `thm:q2-wigner-moyal`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal
open MeasureTheory Filter Complex Real SchwartzMap

namespace BotgeQuantum2Lean.PhaseSpace

section WignerBasic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Cross-Wigner transform on `L²(V)`:
`W(ψ, φ)(x, ξ) = (2π)^{-n} ∫_V e^{-i ⟪y, ξ⟫} ψ(x + y/2) conj(φ(x - y/2)) dy`. -/
def wignerTransform (ψ φ : L2 V) (z : V × V) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
    ∫ y : V, Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ) *
      ψ (z.1 + (1 / 2 : ℝ) • y) * star (φ (z.1 - (1 / 2 : ℝ) • y))

/-- Unitary coordinate scaling + reflection helper: `‖ψ(x + y/2)‖_{L²_y} = 2^{n/2} ‖ψ‖`. -/
theorem memLp_wignerPlus (ψ : L2 V) (x : V) :
    MemLp (fun y : V => ψ (x + (1 / 2 : ℝ) • y)) 2 volume := by
  have h1 : MemLp (fun u : V => ψ (x + u)) 2 volume := by
    have hmp := measurePreserving_add_left volume x
    exact (Lp.memLp ψ).comp_measurePreserving hmp
  have hmap : Measure.map (fun y : V => (1 / 2 : ℝ) • y) volume =
      ENNReal.ofReal |(((1 / 2 : ℝ) ^ Module.finrank ℝ V)⁻¹)| • volume :=
    Measure.map_addHaar_smul volume (by norm_num)
  have hsmul : MemLp (fun u : V => ψ (x + u)) 2
      (Measure.map (fun y : V => (1 / 2 : ℝ) • y) volume) := by
    rw [hmap]; exact h1.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hsmul.aestronglyMeasurable
    (measurable_const_smul (1 / 2 : ℝ)).aemeasurable).mp hsmul

theorem memLp_wignerMinus (φ : L2 V) (x : V) :
    MemLp (fun y : V => φ (x - (1 / 2 : ℝ) • y)) 2 volume := by
  have h1 : MemLp (fun u : V => φ (x + u)) 2 volume :=
    (Lp.memLp φ).comp_measurePreserving (measurePreserving_add_left volume x)
  have hmap : Measure.map (fun y : V => (-(1 / 2 : ℝ)) • y) volume =
      ENNReal.ofReal |(((-(1 / 2 : ℝ)) ^ Module.finrank ℝ V)⁻¹)| • volume :=
    Measure.map_addHaar_smul volume (by norm_num)
  have hsmul : MemLp (fun u : V => φ (x + u)) 2
      (Measure.map (fun y : V => (-(1 / 2 : ℝ)) • y) volume) := by
    rw [hmap]; exact h1.smul_measure ENNReal.ofReal_ne_top
  have h := (memLp_map_measure_iff hsmul.aestronglyMeasurable
    (measurable_const_smul (-(1 / 2 : ℝ))).aemeasurable).mp hsmul
  exact h.ae_eq (Eventually.of_forall fun y => by simp [sub_eq_add_neg])

theorem integral_norm_sq_wignerPlus (ψ : L2 V) (x : V) :
    ∫ y : V, ‖ψ (x + (1 / 2 : ℝ) • y)‖ ^ 2 = (2 : ℝ) ^ Module.finrank ℝ V * ‖ψ‖ ^ 2 := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun u : V => ‖ψ (x + u)‖ ^ 2) (1 / 2 : ℝ)
    (hR := by norm_num), smul_eq_mul,
    integral_add_left_eq_self (μ := volume) (fun u : V => ‖ψ u‖ ^ 2) x, ← L2_norm_sq_eq_integral]
  congr 1; simp [inv_pow]

theorem integral_norm_sq_wignerMinus (φ : L2 V) (x : V) :
    ∫ y : V, ‖φ (x - (1 / 2 : ℝ) • y)‖ ^ 2 = (2 : ℝ) ^ Module.finrank ℝ V * ‖φ‖ ^ 2 := by
  have heq : (fun y : V => ‖φ (x - (1 / 2 : ℝ) • y)‖ ^ 2) =
      fun y : V => ‖φ (x + (-(1 / 2 : ℝ)) • y)‖ ^ 2 := by
    ext y; simp [sub_eq_add_neg]
  rw [heq, Measure.integral_comp_smul volume (fun u : V => ‖φ (x + u)‖ ^ 2) (-(1 / 2 : ℝ)),
    smul_eq_mul,
    integral_add_left_eq_self (μ := volume) (fun u : V => ‖φ u‖ ^ 2) x, ← L2_norm_sq_eq_integral]
  congr 1
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp [inv_pow]

/-- Exact Weyl–Wigner bridge:
`W(ψ, φ)(x, ξ) = π^{-n} ⟪W(2x, 2ξ) (R φ), ψ⟫` (up to unimodular phase), where `(R φ)(u) = φ(-u)`. -/
def parityL2 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : L2 V ≃ₗᵢ[ℂ] L2 V :=
  dilateL2 (LinearEquiv.neg ℝ (M := V))

theorem parityL2_coeFn (φ : L2 V) :
    (parityL2 V φ : V → ℂ) =ᵐ[volume] fun x => φ (-x) := by
  filter_upwards [dilateL2_coeFn (LinearEquiv.neg ℝ (M := V)) φ] with x hx
  have hdet : |LinearMap.det (LinearEquiv.neg ℝ (M := V)).toLinearMap| = 1 := by
    rw [show (LinearEquiv.neg ℝ (M := V)).toLinearMap =
      (-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) by ext v; simp]
    rw [LinearMap.det_smul, LinearMap.det_id]
    simp
  rw [parityL2, hx, hdet, Real.one_rpow, Complex.ofReal_one, one_mul]
  rfl

theorem parityL2_apply_parityL2 (φ : L2 V) : parityL2 V (parityL2 V φ) = φ := by
  apply L2_ext_ae
  have hmp : MeasurePreserving (fun x : V => -x) volume volume :=
    Measure.measurePreserving_neg volume
  filter_upwards [parityL2_coeFn (parityL2 V φ),
    hmp.quasiMeasurePreserving.ae_eq_comp (parityL2_coeFn φ)] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, neg_neg]

/-- Fundamental Wigner–Weyl identity expressing the cross-Wigner function directly as a
coherent-state matrix coefficient of the parity operator `parityL2 V`:
`W(ψ, φ)(x, ξ) = π^{-n} ⟪W(2x, 2ξ) (R φ), ψ⟫`. -/
theorem wignerTransform_eq_parity_inner (ψ φ : L2 V) (z : V × V) :
    wignerTransform ψ φ z =
      ((Real.pi⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
        ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ), ψ⟫_ℂ := by
  rcases z with ⟨x, ξ⟩
  set n := Module.finrank ℝ V
  have hchg : ∫ y : V, Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
        ψ (x + (1 / 2 : ℝ) • y) * star (φ (x - (1 / 2 : ℝ) • y)) =
      ((2 : ℝ) ^ n : ℝ) • ∫ u : V, Complex.exp (-Complex.I * ⟪(2 : ℝ) • (u - x), ξ⟫_ℝ) *
        ψ u * star (φ ((2 : ℝ) • x - u)) := by
    have hsc := Measure.integral_comp_smul_of_nonneg volume
      (fun y : V => Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
        ψ (x + (1 / 2 : ℝ) • y) * star (φ (x - (1 / 2 : ℝ) • y)))
      (2 : ℝ) (hR := by norm_num)
    have hmul : ∫ y : V, Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
          ψ (x + (1 / 2 : ℝ) • y) * star (φ (x - (1 / 2 : ℝ) • y)) =
        (2 : ℝ) ^ n • ∫ w : V, Complex.exp (-Complex.I * ⟪(2 : ℝ) • w, ξ⟫_ℝ) *
          ψ (x + w) * star (φ (x - w)) := by
      have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      calc
        _ = (2 : ℝ) ^ n • (((2 : ℝ) ^ n)⁻¹ • ∫ y : V, _) := by
            rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
        _ = (2 : ℝ) ^ n • ∫ w : V, Complex.exp (-Complex.I * ⟪(2 : ℝ) • w, ξ⟫_ℝ) *
              ψ (x + (1 / 2 : ℝ) • ((2 : ℝ) • w)) *
              star (φ (x - (1 / 2 : ℝ) • ((2 : ℝ) • w))) := by rw [← hsc]
        _ = _ := by
            congr 1; congr 1 with w
            rw [smul_smul]; norm_num
    rw [hmul]
    congr 1
    have htr := integral_sub_right_eq_self (μ := (volume : Measure V))
      (fun w : V => Complex.exp (-Complex.I * ⟪(2 : ℝ) • w, ξ⟫_ℝ) *
        ψ (x + w) * star (φ (x - w))) x
    rw [← htr]
    congr 1 with u
    have h1 : x + (u - x) = u := by abel
    have h2 : x - (u - x) = (2 : ℝ) • x - u := by
      rw [two_smul]; abel
    rw [h1, h2]
  have hcongr : ∫ u : V, star ((schrodingerOp ((2 : ℝ) • (x, ξ)) (parityL2 V φ)) u) * ψ u =
      ∫ u : V, Complex.exp (-Complex.I * ⟪(2 : ℝ) • (u - x), ξ⟫_ℝ) *
        ψ u * star (φ ((2 : ℝ) • x - u)) := by
    apply integral_congr_ae
    have hmp : MeasurePreserving (fun u : V => u - (2 : ℝ) • x) volume volume :=
      measurePreserving_sub_right volume ((2 : ℝ) • x)
    filter_upwards [schrodingerOp_coeFn ((2 : ℝ) • (x, ξ)) (parityL2 V φ),
      hmp.quasiMeasurePreserving.ae_eq_comp (parityL2_coeFn φ)] with u hu1 hu2
    dsimp only [Function.comp_apply] at hu2
    rw [hu1, Prod.smul_fst, Prod.smul_snd, hu2,
      show -(u - (2 : ℝ) • x) = (2 : ℝ) • x - u by abel,
      star_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, inner_smul_left, inner_smul_right, inner_sub_left]
    rw [real_inner_comm ξ u, real_inner_comm ξ x]
    push_cast
    rw [show -(-Complex.I / 2) * (2 * (2 * (⟪ξ, x⟫_ℝ : ℂ))) +
        -Complex.I * (2 * (⟪ξ, u⟫_ℝ : ℂ)) =
        -Complex.I * (2 * ((⟪ξ, u⟫_ℝ : ℂ) - (⟪ξ, x⟫_ℝ : ℂ))) by ring]
    ring
  unfold wignerTransform
  rw [hchg, schrodingerWeyl_op, L2_inner_eq_integral_mul, hcongr, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [← mul_pow]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- Uniform phase-space uncertainty bound: `‖W(ψ, φ)(z)‖ ≤ π^{-n} ‖ψ‖ ‖φ‖`. -/
theorem wignerTransform_norm_le (ψ φ : L2 V) (z : V × V) :
    ‖wignerTransform ψ φ z‖ ≤ Real.pi⁻¹ ^ Module.finrank ℝ V * ‖ψ‖ * ‖φ‖ := by
  rw [wignerTransform_eq_parity_inner, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_assoc]
  gcongr
  calc
    ‖⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ), ψ⟫_ℂ‖
      ≤ ‖(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ)‖ * ‖ψ‖ := norm_inner_le_norm _ _
    _ = ‖φ‖ * ‖ψ‖ := by rw [(schrodingerWeyl V).norm_op_apply, (parityL2 V).norm_map]
    _ = ‖ψ‖ * ‖φ‖ := mul_comm _ _

/-- Continuity of the cross-Wigner transform on phase space `V × V`. -/
theorem continuous_wignerTransform (ψ φ : L2 V) : Continuous (wignerTransform ψ φ) := by
  have heq : wignerTransform ψ φ =
      fun z : V × V => ((Real.pi⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
        ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ), ψ⟫_ℂ := by
    ext z; exact wignerTransform_eq_parity_inner ψ φ z
  rw [heq]
  exact continuous_const.mul
    ((((schrodingerWeyl V).strongCont (parityL2 V φ)).comp (continuous_const_smul (2 : ℝ))).inner
      continuous_const)

/-- Hermitian symmetry: `star (W(ψ, φ)(z)) = W(φ, ψ)(z)`. -/
theorem wignerTransform_star (ψ φ : L2 V) (z : V × V) :
    star (wignerTransform ψ φ z) = wignerTransform φ ψ z := by
  unfold wignerTransform
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self (f := fun y : V =>
    Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ) * φ (z.1 + (1 / 2 : ℝ) • y) *
      (starRingEnd ℂ) (ψ (z.1 - (1 / 2 : ℝ) • y))) volume]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, Complex.ofReal_neg, inner_neg_left, smul_neg, neg_neg,
    neg_mul, mul_neg, sub_eq_add_neg]
  ring

/-- Real-valuedness of the diagonal Wigner function `W(ψ, ψ)`. -/
theorem wignerTransform_im_eq_zero (ψ : L2 V) (z : V × V) :
    (wignerTransform ψ ψ z).im = 0 := by
  have h : (starRingEnd ℂ) (wignerTransform ψ ψ z) = wignerTransform ψ ψ z :=
    wignerTransform_star ψ ψ z
  exact Complex.conj_eq_iff_im.mp h

/-- Phase-space translation covariance: `W(W(a) ψ, W(a) φ)(z) = W(ψ, φ)(z - a)`. -/
theorem wignerTransform_schrodingerOp (a : V × V) (ψ φ : L2 V) (z : V × V) :
    wignerTransform ((schrodingerWeyl V).op a ψ) ((schrodingerWeyl V).op a φ) z =
      wignerTransform ψ φ (z - a) := by
  have hpar_comm : ∀ b : V × V,
      parityL2 V ((schrodingerWeyl V).op b φ) = (schrodingerWeyl V).op (-b) (parityL2 V φ) := by
    intro b
    apply L2_ext_ae
    rw [schrodingerWeyl_op, schrodingerWeyl_op]
    have hmp1 := Measure.measurePreserving_neg (volume : Measure V)
    have hmp2 := measurePreserving_sub_right (volume : Measure V) (-b.1)
    filter_upwards [parityL2_coeFn (schrodingerOp b φ),
      hmp1.quasiMeasurePreserving.ae_eq_comp (schrodingerOp_coeFn b φ),
      schrodingerOp_coeFn (-b) (parityL2 V φ),
      hmp2.quasiMeasurePreserving.ae_eq_comp (parityL2_coeFn φ)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx2 hx4
    rw [hx1, hx2, hx3]
    simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right, neg_neg, sub_neg_eq_add]
    rw [sub_neg_eq_add] at hx4
    rw [hx4]
    congr 2
    abel
  rw [wignerTransform_eq_parity_inner, wignerTransform_eq_parity_inner]
  congr 1
  rw [hpar_comm, (schrodingerWeyl V).op_apply_ccr, inner_smul_left,
    (schrodingerWeyl V).inner_op_right, (schrodingerWeyl V).op_apply_ccr, inner_smul_left,
    ← mul_assoc]
  have hsum : -a + ((2 : ℝ) • z + -a) = (2 : ℝ) • (z - a) := by
    rw [smul_sub, two_smul]; module
  rw [hsum]
  have hph : (starRingEnd ℂ) (Complex.exp (-(Complex.I / 2) * (sympForm ((2 : ℝ) • z) (-a) : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I / 2) *
        (sympForm (-a) ((2 : ℝ) • z + -a) : ℂ))) = 1 := by
    rw [← map_mul, ← Complex.exp_add]
    have hs : sympForm ((2 : ℝ) • z) (-a) + sympForm (-a) ((2 : ℝ) • z + -a) = 0 := by
      rw [sympForm_add_right, sympForm_self, add_zero, sympForm_skew ((2 : ℝ) • z) (-a)]
      ring
    rw [← mul_add, ← Complex.ofReal_add, hs, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      map_one]
  rw [hph, one_mul]

/-- Exact Gaussian ground-state Wigner function:
`W(g₀, g₀)(x, ξ) = π^{-n} e^{-(‖x‖² + ‖ξ‖²)}`. -/
theorem wignerTransform_gaussGround (z : V × V) :
    wignerTransform (gaussGround V) (gaussGround V) z =
      ((Real.pi⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
        Complex.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ)) := by
  have hpar_g : parityL2 V (gaussGround V) = gaussGround V := by
    apply L2_ext_ae
    have hmp := Measure.measurePreserving_neg (volume : Measure V)
    filter_upwards [parityL2_coeFn (gaussGround V),
      hmp.quasiMeasurePreserving.ae_eq_comp (gaussGround_coeFn (V := V)),
      gaussGround_coeFn (V := V)] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]; unfold gaussGroundFun; simp
  rw [wignerTransform_eq_parity_inner, hpar_g]
  congr 1
  rw [show ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (gaussGround V), gaussGround V⟫_ℂ =
      star ⟪gaussGround V, (schrodingerWeyl V).op ((2 : ℝ) • z) (gaussGround V)⟫_ℂ from
      (inner_conj_symm _ _).symm,
    inner_gaussGround_schrodingerOp, Complex.star_def, ← Complex.exp_conj]
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    map_div₀, map_neg, map_ofNat, Complex.conj_ofReal]
  congr 1
  push_cast; ring

/-- Exact **Moyal Orthogonality** on ALL of `L²(V)` — a 3-line corollary of
`wignerTransform_eq_parity_inner'` and `coherent_plancherel_inner`! -/
theorem wignerTransform_moyal (ψ₁ φ₁ ψ₂ φ₂ : L2 V) :
    Integrable (fun z : V × V =>
      star (wignerTransform ψ₁ φ₁ z) * wignerTransform ψ₂ φ₂ z) volume ∧
    ∫ z : V × V, star (wignerTransform ψ₁ φ₁ z) * wignerTransform ψ₂ φ₂ z =
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) * ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₂, φ₁⟫_ℂ := by
  set n := Module.finrank ℝ V
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  have hrewrite : (fun z : V × V => star (wignerTransform ψ₁ φ₁ z) * wignerTransform ψ₂ φ₂ z) =
      fun z : V × V => ((Real.pi⁻¹ ^ n * Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        (star ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₂), ψ₂⟫_ℂ) := by
    ext z
    rw [wignerTransform_eq_parity_inner, wignerTransform_eq_parity_inner,
      star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hrewrite]
  have hhaar : (volume : Measure (V × V)).IsAddHaarMeasure := by
    change (Measure.prod (volume : Measure V) (volume : Measure V)).IsAddHaarMeasure
    infer_instance
  have hcomp_int : Integrable (fun z : V × V =>
      star ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₁), ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₂), ψ₂⟫_ℂ) volume := by
    exact (integrable_coherent_mul (parityL2 V φ₁) ψ₁ (parityL2 V φ₂) ψ₂).comp_smul h2_ne
  refine ⟨hcomp_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hsc : ∫ z : V × V,
      star ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₁), ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op ((2 : ℝ) • z) (parityL2 V φ₂), ψ₂⟫_ℂ =
      ((2 : ℝ) ^ (2 * n))⁻¹ • ∫ w : V × V,
        star ⟪(schrodingerWeyl V).op w (parityL2 V φ₁), ψ₁⟫_ℂ *
          ⟪(schrodingerWeyl V).op w (parityL2 V φ₂), ψ₂⟫_ℂ := by
    have h := Measure.integral_comp_smul_of_nonneg volume
      (fun w : V × V => star ⟪(schrodingerWeyl V).op w (parityL2 V φ₁), ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op w (parityL2 V φ₂), ψ₂⟫_ℂ)
      (2 : ℝ) (hR := by norm_num)
    have hdim : Module.finrank ℝ (V × V) = 2 * n := by
      rw [Module.finrank_prod]; ring
    rwa [hdim] at h
  rw [hsc, Complex.real_smul, ← mul_assoc]
  have hplan := coherent_plancherel_inner (parityL2 V φ₁) ψ₁ (parityL2 V φ₂) ψ₂
  rw [(parityL2 V).inner_map_map] at hplan
  have hpos : (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi)⁻¹ ^ n ≠ 0)
  have hI : ∫ w : V × V, star ⟪(schrodingerWeyl V).op w (parityL2 V φ₁), ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl V).op w (parityL2 V φ₂), ψ₂⟫_ℂ =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * (⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ) := by
    have hinv : (((2 * Real.pi) ^ n : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ (mul_pos two_pos hpi).ne', one_pow,
        Complex.ofReal_one]
    calc
      _ = (((2 * Real.pi) ^ n : ℝ) : ℂ) *
            ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ∫ w : V × V, _) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hplan]
  rw [hI, ← mul_assoc]
  have hcoeff : ((Real.pi⁻¹ ^ n * Real.pi⁻¹ ^ n : ℝ) : ℂ) *
      ((((2 : ℝ) ^ (2 * n))⁻¹ : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [two_mul, pow_add]]
    rw [mul_pow, mul_inv, inv_pow, inv_pow, mul_pow]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hp : Real.pi ^ n ≠ 0 := by positivity
    field_simp [h2, hp]
  rw [hcoeff]; ring

end WignerBasic

/-! ### Marginals, symplectic Fourier duality, and bundled theorem -/

section WignerMarginals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fourier covariance of the cross-Wigner transform:
`W(ℱ ψ, ℱ φ)(x, ξ) = W(ψ, φ)(-ξ, x)`. -/
theorem wignerTransform_physFourier (ψ φ : L2 V) (z : V × V) :
    wignerTransform (physFourier V ψ) (physFourier V φ) z =
      wignerTransform ψ φ (sympJ V z) := by
  have hF_weyl : ∀ (b : V × V) (u : L2 V),
      physFourier V ((schrodingerWeyl V).op b u) =
        (schrodingerWeyl V).op (-(sympJ V b)) (physFourier V u) := by
    intro ⟨q, p⟩ u
    rw [schrodingerWeyl_op, schrodingerWeyl_op, schrodingerOp_apply, schrodingerOp_apply,
      map_smul, physFourier_comp_modL2, physFourier_comp_shiftL2]
    have hbraid := modL2_comp_shiftL2 (-q) p (physFourier V u)
    have hinv : shiftL2 p (modL2 (-q) (physFourier V u)) =
        Complex.exp (-Complex.I * ⟪-q, p⟫_ℝ) • modL2 (-q) (shiftL2 p (physFourier V u)) := by
      rw [hbraid, smul_smul, ← Complex.exp_add]
      have hz : -Complex.I * (⟪-q, p⟫_ℝ : ℂ) + Complex.I * (⟪-q, p⟫_ℝ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_smul]
    rw [hinv, smul_smul, ← Complex.exp_add]
    simp only [sympJ_apply, Prod.fst_neg, Prod.snd_neg, neg_neg]
    congr 1; congr 1
    rw [inner_neg_left, inner_neg_right, real_inner_comm p q]; push_cast; ring
  have hF_par : physFourier V (parityL2 V φ) = parityL2 V (physFourier V φ) := by
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine hdense.induction_on (p := fun u => physFourier V (parityL2 V u) =
        parityL2 V (physFourier V u)) φ ?_ ?_
    · exact isClosed_eq
        ((physFourier V).continuous.comp (parityL2 V).continuous)
        ((parityL2 V).continuous.comp (physFourier V).continuous)
    intro f
    have hpf_ae : (parityL2 V (f.toLp 2 volume) : V → ℂ) =ᵐ[volume] fun x => f (-x) := by
      filter_upwards [parityL2_coeFn (f.toLp 2 volume),
        (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae_eq_comp
          (SchwartzMap.coeFn_toLp f 2 volume)] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx2; rw [hx1, hx2]
    have hpf_int : Integrable (parityL2 V (f.toLp 2 volume) : V → ℂ) volume :=
      f.integrable.comp_neg.congr hpf_ae.symm
    apply L2_ext_ae
    change (physFourier V (parityL2 V (f.toLp 2 volume)) : V → ℂ) =ᵐ[volume]
      (parityL2 V (physFourier V (f.toLp 2 volume)) : V → ℂ)
    filter_upwards [physFourier_coeFn_of_integrable (parityL2 V (f.toLp 2 volume)) hpf_int,
      parityL2_coeFn (physFourier V (f.toLp 2 volume)),
      (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae_eq_comp
        (physFourier_schwartz_coeFn f)] with ξ hξ1 hξ2 hξ3
    dsimp only [Function.comp_apply] at hξ3
    rw [hξ1, hξ2, hξ3]
    unfold physFourierFun
    congr 1
    calc
      ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * (parityL2 V (f.toLp 2 volume)) x
        = ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f (-x) := by
          apply integral_congr_ae; filter_upwards [hpf_ae] with x hx; rw [hx]
      _ = ∫ y : V, Complex.exp (-Complex.I * ⟪-y, ξ⟫_ℝ) * f y := by
          simpa using integral_neg_eq_self
            (fun y : V => Complex.exp (-Complex.I * ⟪-y, ξ⟫_ℝ) * f y) volume
      _ = ∫ y : V, Complex.exp (-Complex.I * ⟪y, -ξ⟫_ℝ) * f y := by
          congr 1 with y; rw [inner_neg_left, inner_neg_right]
  rw [wignerTransform_eq_parity_inner, wignerTransform_eq_parity_inner]
  congr 1
  rw [← (physFourier V).inner_map_map ((schrodingerWeyl V).op ((2 : ℝ) • sympJ V z)
    (parityL2 V φ)) ψ, hF_weyl, hF_par, map_smul, sympJ_sympJ, smul_neg, neg_neg]

/-- Position marginal on Schwartz states: `∫_V W(ψ, ψ)(x, ξ) dξ = ‖ψ x‖²`. -/
theorem wignerTransform_marginal_pos (ψ : 𝓢(V, ℂ)) (x : V) :
    ∫ ξ : V, wignerTransform (ψ.toLp 2 volume) (ψ.toLp 2 volume) (x, ξ) = (‖ψ x‖ ^ 2 : ℂ) := by
  set n := Module.finrank ℝ V
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  let f (y : V) : ℂ := ψ (x + (1 / 2 : ℝ) • y) * star (ψ (x - (1 / 2 : ℝ) • y))
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (ψ.continuous.comp (continuous_const.add (continuous_const_smul _))).mul
      (ψ.continuous.comp (continuous_const.sub (continuous_const_smul _))).star
  have hf_int : Integrable f volume := by
    have hb : ∀ y : V, ‖f y‖ ≤ (SchwartzMap.seminorm ℝ 0 0 ψ) * ‖ψ (x + (1 / 2 : ℝ) • y)‖ := by
      intro y; rw [norm_mul, norm_star]
      have hle : ‖ψ (x - (1 / 2 : ℝ) • y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
        simpa using ψ.le_seminorm ℝ 0 0 (x - (1 / 2 : ℝ) • y)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have h1 : Integrable (fun y : V => ‖ψ (x + (1 / 2 : ℝ) • y)‖) volume := by
      have hcomp := (ψ.integrable.norm.comp_add_left (μ := volume) x).comp_smul
        (by norm_num : (1 / 2 : ℝ) ≠ 0)
      exact hcomp
    exact (h1.const_mul _).mono' hf_cont.aestronglyMeasurable (Eventually.of_forall hb)
  have hFf_int : Integrable (𝓕 f) volume := by
    let ψs : 𝓢(V, ℂ) := SchwartzMap.compSubConstCLM ℂ (-x) ψ
    let ψp : 𝓢(V, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv V (1 / 2 : ℝ) (by norm_num)).toContinuousLinearEquiv ψs
    let ψm : 𝓢(V, ℂ) :=
      SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (scaleEquiv V (-(1 / 2 : ℝ)) (by norm_num)).toContinuousLinearEquiv ψs)
    let fs : 𝓢(V, ℂ) := SchwartzMap.smulLeftCLM ℂ (ψm : V → ℂ) ψp
    have hfs_eq : (fs : V → ℂ) = f := by
      ext y
      rw [show fs y = ψm y * ψp y from
        SchwartzMap.smulLeftCLM_apply_apply ψm.hasTemperateGrowth ψp y]
      change (starRingEnd ℂ) (ψ ((-(1 / 2 : ℝ)) • y - (-x))) *
        ψ ((1 / 2 : ℝ) • y - (-x)) =
        ψ (x + (1 / 2 : ℝ) • y) * star (ψ (x - (1 / 2 : ℝ) • y))
      rw [mul_comm, Complex.star_def]
      congr 1
      · congr 1; abel
      · congr 1; congr 1; rw [neg_smul]; abel
    rw [← hfs_eq]
    exact (𝓕 fs).integrable
  have hcongr : ∀ ξ : V,
      wignerTransform (ψ.toLp 2 volume) (ψ.toLp 2 volume) (x, ξ) =
        (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    unfold wignerTransform
    congr 1
    have h1 : (fun y : V => (ψ.toLp 2 volume) (x + (1 / 2 : ℝ) • y)) =ᵐ[volume]
        fun y : V => ψ (x + (1 / 2 : ℝ) • y) := by
      have hq1 : QuasiMeasurePreserving (fun y : V => (1 / 2 : ℝ) • y) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num)
      have hq2 : QuasiMeasurePreserving (fun u : V => x + u) volume volume :=
        (measurePreserving_add_left volume x).quasiMeasurePreserving
      exact (hq2.comp hq1).ae_eq_comp (SchwartzMap.coeFn_toLp ψ 2 volume)
    have h2 : (fun y : V => (ψ.toLp 2 volume) (x - (1 / 2 : ℝ) • y)) =ᵐ[volume]
        fun y : V => ψ (x - (1 / 2 : ℝ) • y) := by
      have hq1 : QuasiMeasurePreserving (fun y : V => (-(1 / 2 : ℝ)) • y) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num)
      have hq2 : QuasiMeasurePreserving (fun u : V => x + u) volume volume :=
        (measurePreserving_add_left volume x).quasiMeasurePreserving
      have hq := (hq2.comp hq1).ae_eq_comp (SchwartzMap.coeFn_toLp ψ 2 volume)
      filter_upwards [hq] with y hy
      dsimp only [Function.comp_apply] at hy
      simpa [sub_eq_add_neg] using hy
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2, smul_eq_mul, mul_assoc]
    congr 2
    rw [inner_smul_right]
    have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
    push_cast; field_simp [hpiC]
  simp_rw [hcongr]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (𝓕 f) h2pi.le,
    Complex.real_smul, ← mul_assoc]
  have hcancel : (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ h2pi.ne', one_pow, Complex.ofReal_one]
  rw [hcancel, one_mul]
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) 0
  rw [Real.fourierInv_eq'] at hinv
  have h0 : ∫ w : V, (𝓕 f) w = f 0 := by simpa using hinv
  rw [h0]
  simp [f, Complex.mul_conj']

/-- Momentum marginal on Schwartz states: `∫_V W(ψ, ψ)(x, ξ) dx = ‖physFourierFun ψ ξ‖²`. -/
theorem wignerTransform_marginal_mom (ψ : 𝓢(V, ℂ)) (ξ : V) :
    ∫ x : V, wignerTransform (ψ.toLp 2 volume) (ψ.toLp 2 volume) (x, ξ) =
      (‖physFourierFun ψ ξ‖ ^ 2 : ℂ) := by
  let ψhat : 𝓢(V, ℂ) :=
    (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv V (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))).toContinuousLinearEquiv
        (𝓕 ψ)
  have hhat_eq : ∀ w : V, ψhat w = physFourierFun ψ w := by
    intro w
    rw [physFourierFun_eq_fourier]
    rfl
  have hF_lp : physFourier V (ψ.toLp 2 volume) = ψhat.toLp 2 volume := by
    apply L2_ext_ae
    filter_upwards [physFourier_schwartz_coeFn ψ,
      SchwartzMap.coeFn_toLp ψhat 2 volume] with w hw1 hw2
    rw [hw1, hw2, hhat_eq]
  have hcov : ∀ x : V,
      wignerTransform (ψ.toLp 2 volume) (ψ.toLp 2 volume) (x, ξ) =
        wignerTransform (ψhat.toLp 2 volume) (ψhat.toLp 2 volume) (ξ, -x) := by
    intro x
    rw [← hF_lp, wignerTransform_physFourier]
    simp [sympJ_apply]
  simp_rw [hcov]
  rw [integral_neg_eq_self (fun x : V =>
    wignerTransform (ψhat.toLp 2 volume) (ψhat.toLp 2 volume) (ξ, x)) volume,
    wignerTransform_marginal_pos ψhat ξ, hhat_eq]

/-- **Theorem 1.2 (`thm:q2-wigner-moyal`)**: Cross-Wigner transform uncertainty bound,
real-valuedness, translation & Fourier covariance, Gaussian ground-state formula, and exact Moyal
orthogonality on all of `L²(V)`. -/
theorem thm_wigner_moyal (ψ₁ φ₁ ψ₂ φ₂ : L2 V) :
    (∀ z : V × V, ‖wignerTransform ψ₁ φ₁ z‖ ≤ Real.pi⁻¹ ^ Module.finrank ℝ V * ‖ψ₁‖ * ‖φ₁‖) ∧
    (∀ z : V × V, (wignerTransform ψ₁ ψ₁ z).im = 0) ∧
    (∀ a z : V × V,
      wignerTransform ((schrodingerWeyl V).op a ψ₁) ((schrodingerWeyl V).op a φ₁) z =
        wignerTransform ψ₁ φ₁ (z - a)) ∧
    (∀ z : V × V,
      wignerTransform (physFourier V ψ₁) (physFourier V φ₁) z =
        wignerTransform ψ₁ φ₁ (sympJ V z)) ∧
    (∀ z : V × V,
      wignerTransform (gaussGround V) (gaussGround V) z =
        ((Real.pi⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) *
          Complex.exp (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ))) ∧
    (Integrable (fun z : V × V =>
      star (wignerTransform ψ₁ φ₁ z) * wignerTransform ψ₂ φ₂ z) volume ∧
      ∫ z : V × V, star (wignerTransform ψ₁ φ₁ z) * wignerTransform ψ₂ φ₂ z =
        (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) * ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₂, φ₁⟫_ℂ) :=
  ⟨wignerTransform_norm_le ψ₁ φ₁,
   wignerTransform_im_eq_zero ψ₁,
   fun a z => wignerTransform_schrodingerOp a ψ₁ φ₁ z,
   wignerTransform_physFourier ψ₁ φ₁,
   wignerTransform_gaussGround,
   wignerTransform_moyal ψ₁ φ₁ ψ₂ φ₂⟩

end WignerMarginals

end BotgeQuantum2Lean.PhaseSpace
