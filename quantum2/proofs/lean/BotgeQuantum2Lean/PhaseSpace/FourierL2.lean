/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Physics-Normalized Fourier Transform, Dilations, and Weyl Generators on `L²(V)`

Sets up the Euclidean `L²` space `L2 V := Lp ℂ 2 volume` over any finite-dimensional real inner
product space `V`, together with the concrete unitary building blocks of Part I:

* `dilateL2 e`: unitary linear-equivalence dilation `x ↦ |det e|^{-1/2} ψ(e⁻¹ x)`.
* `scaleL2 r hr`: scalar dilation `x ↦ |r|^{-n/2} ψ(r⁻¹ x)`.
* `physFourier V` and `physFourierInv V`: physics-normalized unitary Fourier transform with kernel
  `(2π)^{-n/2} e^{-i ⟪x, ξ⟫}`.
* `shiftL2 q` and `modL2 p`: strongly continuous translation and modulation unitaries, with their
  Fourier intertwining laws.
* `gaussGround V`: normalized Gaussian ground state `π^{-n/4} e^{-‖x‖²/2}` fixed by `physFourier`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal ContDiff
open MeasureTheory Filter Complex Real SchwartzMap

namespace BotgeQuantum2Lean.PhaseSpace

/-- The complex Hilbert space `L²(V, ℂ)` with respect to Lebesgue/Haar `volume`. -/
abbrev L2 (V : Type*) [MeasureSpace V] :=
  MeasureTheory.Lp (α := V) ℂ 2 volume

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Complex Euclidean `n`-space `ℂⁿ`. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

section BasicHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Every `L²` inner product equals the Bochner integral of `⟪f x, g x⟫_ℂ`. -/
theorem L2_inner_eq_integral (f g : L2 V) :
    ⟪f, g⟫_ℂ = ∫ x : V, ⟪f x, g x⟫_ℂ :=
  L2.inner_def f g

/-- Every `L²` inner product equals `∫ star (f x) * g x`. -/
theorem L2_inner_eq_integral_mul (f g : L2 V) :
    ⟪f, g⟫_ℂ = ∫ x : V, star (f x) * g x := by
  rw [L2_inner_eq_integral]
  congr 1 with x
  rw [RCLike.inner_apply, Complex.star_def, mul_comm]

/-- Every `L²` squared norm equals the Bochner integral of `‖f x‖ ^ 2`. -/
theorem L2_norm_sq_eq_integral (f : L2 V) :
    ‖f‖ ^ 2 = ∫ x : V, ‖f x‖ ^ 2 := by
  have h : (‖f‖ ^ 2 : ℂ) = ∫ x : V, (‖f x‖ ^ 2 : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using L2_inner_eq_integral f f
  rw [← Complex.ofReal_inj]
  have hcast : ((∫ x : V, ‖f x‖ ^ 2 : ℝ) : ℂ) = ∫ x : V, (‖f x‖ ^ 2 : ℂ) := by
    rw [show (fun x : V => (‖f x‖ ^ 2 : ℂ)) = fun x => Complex.ofRealLI (‖f x‖ ^ 2) by
      ext x; simp]
    exact (Complex.ofRealLI.integral_comp_comm _).symm
  rw [Complex.ofReal_pow, hcast]
  exact h

/-- Two `L²` functions whose pointwise representatives agree a.e. are equal. -/
theorem L2_ext_ae {f g : L2 V} (h : (f : V → ℂ) =ᵐ[volume] (g : V → ℂ)) : f = g :=
  Lp.ext h

/-- Pointwise multiplication by a continuous unimodular function preserves `MemLp 2`. -/
theorem memLp_mul_unitPhase {φ : V → ℂ} (hcont : Continuous φ) (hnorm : ∀ x, ‖φ x‖ = 1)
    (f : L2 V) : MemLp (fun x => φ x * f x) 2 volume := by
  refine (Lp.memLp f).norm.mono' (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  rw [norm_mul, hnorm x, one_mul]

/-- Unitary multiplication operator on `L2 V` induced by a continuous unimodular phase `φ`. -/
def mulPhaseL2 (φ : V → ℂ) (hcont : Continuous φ) (hnorm : ∀ x, ‖φ x‖ = 1) :
    L2 V ≃ₗᵢ[ℂ] L2 V :=
  let toF (f : L2 V) : L2 V := (memLp_mul_unitPhase hcont hnorm f).toLp _
  let invF (f : L2 V) : L2 V :=
    (memLp_mul_unitPhase hcont.star (fun x => by simp [hnorm x]) f).toLp _
  { toFun := toF
    invFun := invF
    map_add' := fun f g => by
      apply L2_ext_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm (f + g)),
        Lp.coeFn_add (toF f) (toF g),
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm f),
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm g),
        Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hx5
      change (toF (f + g)) x = (toF f + toF g) x
      rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply, mul_add]
    map_smul' := fun c f => by
      apply L2_ext_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm (c • f)),
        Lp.coeFn_smul c (toF f),
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm f),
        Lp.coeFn_smul c f] with x hx1 hx2 hx3 hx4
      change (toF (c • f)) x = (c • toF f) x
      rw [hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    left_inv := fun f => by
      apply L2_ext_ae
      filter_upwards [
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont.star (fun x => by simp [hnorm x]) (toF f)),
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm f)] with x hx1 hx2
      rw [hx1, hx2, Pi.star_apply, ← mul_assoc, Complex.star_def, Complex.conj_mul', hnorm x]
      simp
    right_inv := fun f => by
      apply L2_ext_ae
      filter_upwards [
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm (invF f)),
        MemLp.coeFn_toLp (memLp_mul_unitPhase hcont.star (fun x => by simp [hnorm x]) f)]
        with x hx1 hx2
      rw [hx1, hx2, Pi.star_apply, ← mul_assoc, mul_comm (φ x) (star (φ x)), Complex.star_def,
        Complex.conj_mul', hnorm x]
      simp
    norm_map' := fun f => by
      have hsq : ‖toF f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm f)] with x hx
        rw [hx, norm_mul, hnorm x, one_mul]
      change ‖toF f‖ = ‖f‖
      nlinarith [norm_nonneg (toF f), norm_nonneg f] }

theorem mulPhaseL2_coeFn (φ : V → ℂ) (hcont : Continuous φ) (hnorm : ∀ x, ‖φ x‖ = 1)
    (f : L2 V) : (mulPhaseL2 φ hcont hnorm f : V → ℂ) =ᵐ[volume] fun x => φ x * f x := by
  exact MemLp.coeFn_toLp (memLp_mul_unitPhase hcont hnorm f)

theorem mulPhaseL2_symm (φ : V → ℂ) (hcont : Continuous φ) (hnorm : ∀ x, ‖φ x‖ = 1) :
    (mulPhaseL2 φ hcont hnorm).symm =
      mulPhaseL2 (fun x => star (φ x)) hcont.star (fun x => by simp [hnorm x]) := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [
    MemLp.coeFn_toLp (memLp_mul_unitPhase hcont.star (fun x => by simp [hnorm x]) f),
    mulPhaseL2_coeFn (fun x => star (φ x)) hcont.star (fun x => by simp [hnorm x]) f]
    with x hx1 hx2
  rw [hx2]
  exact hx1

end BasicHelpers

/-! ### Unitary linear-equivalence and scalar dilations on `L²(V)` -/

section Dilations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Determinant of a linear equivalence on `V` is nonzero. -/
theorem linearEquiv_det_ne_zero (e : V ≃ₗ[ℝ] V) : LinearMap.det e.toLinearMap ≠ 0 := by
  have h : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one h

/-- Pushforward of `volume` by a linear equivalence rescales by `|det e|⁻¹`. -/
theorem map_linearEquiv_volume (e : V ≃ₗ[ℝ] V) :
    Measure.map e volume = ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume (linearEquiv_det_ne_zero e)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Determinant of `e.symm` equals the inverse determinant of `e`. -/
theorem linearEquiv_det_symm (e : V ≃ₗ[ℝ] V) :
    LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := by
  have h : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_right h

/-- Precomposing an `L²` function with `e.symm` scaled by `|det e|^{-1/2}` preserves `MemLp 2`. -/
theorem memLp_dilateFun (e : V ≃ₗ[ℝ] V) (f : L2 V) :
    MemLp (fun x : V =>
      ((|LinearMap.det e.toLinearMap| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (e.symm x)) 2 volume := by
  set c : ℝ := |LinearMap.det e.toLinearMap| ^ (-(1 / 2 : ℝ))
  have hmeas_symm : Measurable (e.symm : V → V) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hcomp_mem : MemLp (fun x => f (e.symm x)) 2 volume := by
    have hsmul_mem : MemLp (f : V → ℂ) 2 (Measure.map e.symm volume) := by
      rw [map_linearEquiv_volume e.symm]
      exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
    have hae : AEStronglyMeasurable (f : V → ℂ) (Measure.map e.symm volume) :=
      hsmul_mem.aestronglyMeasurable
    exact (memLp_map_measure_iff hae hmeas_symm.aemeasurable).mp hsmul_mem
  exact hcomp_mem.const_mul (c : ℂ)

/-- Unitary dilation `(dilateL2 e ψ)(x) = |det e|^{-1/2} ψ(e⁻¹ x)` on `L2 V`. -/
def dilateL2 (e : V ≃ₗ[ℝ] V) : L2 V ≃ₗᵢ[ℂ] L2 V :=
  let c (g : V ≃ₗ[ℝ] V) : ℝ := |LinearMap.det g.toLinearMap| ^ (-(1 / 2 : ℝ))
  let toF (g : V ≃ₗ[ℝ] V) (f : L2 V) : L2 V := (memLp_dilateFun g f).toLp _
  have hqmp (g : V ≃ₗ[ℝ] V) : QuasiMeasurePreserving (g.symm : V → V) volume volume := by
    refine ⟨g.symm.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
    rw [map_linearEquiv_volume g.symm]
    exact Measure.smul_absolutelyContinuous
  have hcomp : ∀ (g₁ g₂ : V ≃ₗ[ℝ] V) (f : L2 V), toF g₁ (toF g₂ f) = toF (g₂.trans g₁) f := by
    intro g₁ g₂ f
    apply L2_ext_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun g₁ (toF g₂ f)),
      (hqmp g₁).ae_eq_comp (MemLp.coeFn_toLp (memLp_dilateFun g₂ f)),
      MemLp.coeFn_toLp (memLp_dilateFun (g₂.trans g₁) f)] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have hdet : LinearMap.det (g₂.trans g₁).toLinearMap =
        LinearMap.det g₁.toLinearMap * LinearMap.det g₂.toLinearMap :=
      LinearMap.det_comp g₁.toLinearMap g₂.toLinearMap
    rw [hdet, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hid : ∀ f : L2 V, toF (LinearEquiv.refl ℝ V) f = f := by
    intro f
    apply L2_ext_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun (LinearEquiv.refl ℝ V) f)] with x hx
    rw [hx]
    simp
  { toFun := toF e
    invFun := toF e.symm
    map_add' := fun f g => by
      apply L2_ext_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun e (f + g)),
        Lp.coeFn_add (toF e f) (toF e g),
        MemLp.coeFn_toLp (memLp_dilateFun e f),
        MemLp.coeFn_toLp (memLp_dilateFun e g),
        (hqmp e).ae_eq_comp (Lp.coeFn_add f g)] with x hx1 hx2 hx3 hx4 hx5
      change (toF e (f + g)) x = (toF e f + toF e g) x
      dsimp only [Function.comp_apply] at hx5
      rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply, mul_add]
    map_smul' := fun r f => by
      apply L2_ext_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun e (r • f)),
        Lp.coeFn_smul r (toF e f),
        MemLp.coeFn_toLp (memLp_dilateFun e f),
        (hqmp e).ae_eq_comp (Lp.coeFn_smul r f)] with x hx1 hx2 hx3 hx4
      change (toF e (r • f)) x = (r • toF e f) x
      dsimp only [Function.comp_apply] at hx4
      rw [hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    left_inv := fun f => by rw [hcomp, LinearEquiv.self_trans_symm, hid]
    right_inv := fun f => by rw [hcomp, LinearEquiv.symm_trans_self, hid]
    norm_map' := fun f => by
      have hdet_pos : 0 < |LinearMap.det e.toLinearMap| := abs_pos.mpr (linearEquiv_det_ne_zero e)
      have hsq : ‖toF e f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
        have hcongr : ∫ x : V, ‖(toF e f) x‖ ^ 2 =
            ∫ x : V, (c e) ^ 2 * ‖f (e.symm x)‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun e f)] with x hx
          rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        rw [hcongr, integral_const_mul]
        have hchg : ∫ x : V, ‖f (e.symm x)‖ ^ 2 =
            ∫ y : V, ‖f y‖ ^ 2 ∂(Measure.map e.symm volume) :=
          (integral_map_equiv e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
            (fun y => ‖f y‖ ^ 2)).symm
        rw [hchg, map_linearEquiv_volume e.symm, integral_smul_measure, smul_eq_mul,
          linearEquiv_det_symm, inv_inv, ENNReal.toReal_ofReal (abs_nonneg _), ← mul_assoc]
        have hcancel : (c e) ^ 2 * |LinearMap.det e.toLinearMap| = 1 := by
          dsimp only [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
          norm_num
          rw [Real.rpow_neg_one, inv_mul_cancel₀ hdet_pos.ne']
        rw [hcancel, one_mul]
      change ‖toF e f‖ = ‖f‖
      nlinarith [norm_nonneg (toF e f), norm_nonneg f] }

theorem dilateL2_coeFn (e : V ≃ₗ[ℝ] V) (f : L2 V) :
    (dilateL2 e f : V → ℂ) =ᵐ[volume]
      fun x => ((|LinearMap.det e.toLinearMap| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (e.symm x) := by
  exact MemLp.coeFn_toLp (memLp_dilateFun e f)

theorem dilateL2_trans (e₁ e₂ : V ≃ₗ[ℝ] V) :
    dilateL2 (e₁.trans e₂) = (dilateL2 e₁).trans (dilateL2 e₂) := by
  ext f : 1
  apply L2_ext_ae
  have hqmp : QuasiMeasurePreserving (e₂.symm : V → V) volume volume := by
    refine ⟨e₂.symm.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
    rw [map_linearEquiv_volume e₂.symm]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [dilateL2_coeFn (e₁.trans e₂) f,
    dilateL2_coeFn e₂ (dilateL2 e₁ f),
    hqmp.ae_eq_comp (dilateL2_coeFn e₁ f)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [LinearIsometryEquiv.trans_apply, hx1, hx2, hx3, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have hdet : LinearMap.det (e₁.trans e₂).toLinearMap =
      LinearMap.det e₂.toLinearMap * LinearMap.det e₁.toLinearMap :=
    LinearMap.det_comp e₂.toLinearMap e₁.toLinearMap
  rw [hdet, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem dilateL2_refl : dilateL2 (LinearEquiv.refl ℝ V) = LinearIsometryEquiv.refl ℂ (L2 V) := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [dilateL2_coeFn (LinearEquiv.refl ℝ V) f] with x hx
  rw [hx]; simp

theorem dilateL2_symm (e : V ≃ₗ[ℝ] V) : (dilateL2 e).symm = dilateL2 e.symm := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_dilateFun e.symm f),
    dilateL2_coeFn e.symm f] with x hx1 hx2
  change (MemLp.toLp _ (memLp_dilateFun e.symm f)) x = (dilateL2 e.symm f) x
  rw [hx1, hx2]

/-- Scalar linear equivalence `x ↦ r • x` for `r ≠ 0`. -/
def scaleEquiv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : ℝ) (hr : r ≠ 0) :
    V ≃ₗ[ℝ] V :=
  LinearEquiv.smulOfNeZero ℝ V r hr

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem det_scaleEquiv (r : ℝ) (hr : r ≠ 0) :
    LinearMap.det (scaleEquiv V r hr).toLinearMap = r ^ Module.finrank ℝ V := by
  change LinearMap.det (r • (LinearMap.id : V →ₗ[ℝ] V)) = r ^ Module.finrank ℝ V
  simp

/-- Unitary scalar dilation `(scaleL2 r hr ψ)(x) = |r|^{-n/2} ψ(r⁻¹ • x)` on `L2 V`. -/
def scaleL2 (r : ℝ) (hr : r ≠ 0) : L2 V ≃ₗᵢ[ℂ] L2 V :=
  dilateL2 (scaleEquiv V r hr)

theorem scaleL2_coeFn (r : ℝ) (hr : r ≠ 0) (f : L2 V) :
    (scaleL2 r hr f : V → ℂ) =ᵐ[volume]
      fun x => ((|r| ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * f (r⁻¹ • x) := by
  filter_upwards [dilateL2_coeFn (scaleEquiv V r hr) f] with x hx
  change (dilateL2 (scaleEquiv V r hr) f) x = _
  rw [hx]
  have hpow : |LinearMap.det (scaleEquiv V r hr).toLinearMap| ^ (-(1 / 2 : ℝ)) =
      |r| ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
    rw [det_scaleEquiv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r)]
    congr 1; ring
  rw [hpow]; rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaleL2_symm_aux (r : ℝ) (hr : r ≠ 0) :
    (scaleEquiv V r hr).symm = scaleEquiv V r⁻¹ (inv_ne_zero hr) := by
  ext x; simp [scaleEquiv, Units.smul_def]

theorem scaleL2_symm (r : ℝ) (hr : r ≠ 0) :
    (scaleL2 (V := V) r hr).symm = scaleL2 r⁻¹ (inv_ne_zero hr) := by
  rw [scaleL2, dilateL2_symm, scaleL2, scaleL2_symm_aux]

end Dilations

/-! ### Physics-normalized unitary Fourier transform on `L²(V)` -/

section PhysFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Physics-normalized unitary Fourier transform on `L²(V)`:
`(physFourier V f)(ξ) = (2π)^{-n/2} ∫ e^{-i ⟪x, ξ⟫} f(x) dx` for `f ∈ L¹ ∩ L²`. -/
def physFourier (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : L2 V ≃ₗᵢ[ℂ] L2 V :=
  (Lp.fourierTransformₗᵢ V ℂ).trans (scaleL2 (2 * Real.pi) (by positivity))

/-- Inverse physics-normalized unitary Fourier transform on `L²(V)`:
`(physFourierInv V f)(x) = (2π)^{-n/2} ∫ e^{i ⟪x, ξ⟫} f(ξ) dξ` for `f ∈ L¹ ∩ L²`. -/
def physFourierInv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : L2 V ≃ₗᵢ[ℂ] L2 V :=
  (physFourier V).symm

/-- Pointwise physics-normalized Fourier integral. -/
def physFourierFun (f : V → ℂ) (ξ : V) : ℂ :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
    ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f x

/-- Pointwise inverse physics-normalized Fourier integral. -/
def physFourierInvFun (f : V → ℂ) (x : V) : ℂ :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
    ∫ ξ : V, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * f ξ

theorem physFourierFun_eq_fourier (f : V → ℂ) (ξ : V) :
    physFourierFun f ξ =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) := by
  unfold physFourierFun
  congr 1
  rw [Real.fourier_eq']
  congr 1 with x
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

theorem physFourierInvFun_eq_fourierInv (f : V → ℂ) (x : V) :
    physFourierInvFun f x =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕⁻ f) ((2 * Real.pi)⁻¹ • x) := by
  unfold physFourierInvFun
  congr 1
  rw [Real.fourierInv_eq']
  congr 1 with ξ
  rw [smul_eq_mul]
  congr 2
  rw [inner_smul_right, real_inner_comm ξ x]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

/-- On Schwartz functions, `physFourier` equals `physFourierFun` a.e. -/
theorem physFourier_schwartz_coeFn (f : 𝓢(V, ℂ)) :
    (physFourier V (f.toLp 2 volume) : V → ℂ) =ᵐ[volume] physFourierFun f := by
  have hqmp : QuasiMeasurePreserving (fun ξ : V => (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (by positivity))
  have h1 : (physFourier V (f.toLp 2 volume) : V → ℂ) =ᵐ[volume]
      fun ξ => (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ((𝓕 f).toLp 2 volume) ((2 * Real.pi)⁻¹ • ξ) := by
    filter_upwards [scaleL2_coeFn (2 * Real.pi) (by positivity)
      (Lp.fourierTransformₗᵢ V ℂ (f.toLp 2 volume))] with ξ hξ
    change (scaleL2 (2 * Real.pi) (by positivity) (Lp.fourierTransformₗᵢ V ℂ (f.toLp 2 volume))) ξ
      = _
    rw [hξ, abs_of_pos (by positivity)]
    change _ * ((𝓕 (f.toLp 2 volume)) ((2 * Real.pi)⁻¹ • ξ)) = _
    rw [SchwartzMap.toLp_fourier_eq f]
  filter_upwards [h1, hqmp.ae_eq_comp (SchwartzMap.coeFn_toLp (𝓕 f) 2 volume)] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ2
  rw [hξ1, hξ2, physFourierFun_eq_fourier]
  rfl

/-- On Schwartz functions, `physFourierInv` equals `physFourierInvFun` a.e. -/
theorem physFourierInv_schwartz_coeFn (f : 𝓢(V, ℂ)) :
    (physFourierInv V (f.toLp 2 volume) : V → ℂ) =ᵐ[volume] physFourierInvFun f := by
  have hpi : 0 < (2 * Real.pi : ℝ) := by positivity
  have hinv : physFourierInv V (f.toLp 2 volume) =
      (Lp.fourierTransformₗᵢ V ℂ).symm
        (scaleL2 (2 * Real.pi)⁻¹ (inv_ne_zero hpi.ne') (f.toLp 2 volume)) := by
    rw [physFourierInv, LinearIsometryEquiv.symm_apply_eq, physFourier,
      LinearIsometryEquiv.trans_apply, (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply,
      ← scaleL2_symm (2 * Real.pi) hpi.ne', LinearIsometryEquiv.apply_symm_apply]
  rw [hinv]
  let g : 𝓢(V, ℂ) :=
    (((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleEquiv V (2 * Real.pi) hpi.ne').toContinuousLinearEquiv f
  have hqmp : QuasiMeasurePreserving (fun y : V => (2 * Real.pi) • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi.ne'
  have hsc : scaleL2 (2 * Real.pi)⁻¹ (inv_ne_zero hpi.ne') (f.toLp 2 volume) = g.toLp 2 volume := by
    apply L2_ext_ae
    filter_upwards [scaleL2_coeFn (2 * Real.pi)⁻¹ (inv_ne_zero hpi.ne') (f.toLp 2 volume),
      hqmp.ae_eq_comp (SchwartzMap.coeFn_toLp f 2 volume),
      SchwartzMap.coeFn_toLp g 2 volume] with y hy1 hy2 hy3
    dsimp only [Function.comp_apply] at hy2
    rw [hy1, hy3, inv_inv, hy2]
    have hpow : |(2 * Real.pi)⁻¹| ^ (-(Module.finrank ℝ V : ℝ) / 2) =
        (2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
      rw [abs_of_pos (inv_pos.mpr hpi), Real.inv_rpow hpi.le, ← Real.rpow_neg hpi.le]
      congr 1; ring
    rw [hpow]
    change (((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * f ((2 * Real.pi) • y) =
      (((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * f ((2 * Real.pi) • y)
    rfl
  rw [hsc]
  have hf_eq : (Lp.fourierTransformₗᵢ V ℂ).symm (g.toLp 2 volume) = (𝓕⁻ g).toLp 2 volume :=
    SchwartzMap.toLp_fourierInv_eq g
  rw [hf_eq]
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ g) 2 volume] with x hx
  rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hcongr : ∫ y : V, Complex.exp ((2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) * Complex.I) • g y =
      (((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ y : V, Complex.exp (Complex.I * ⟪(2 * Real.pi) • y, x⟫_ℝ) *
          f ((2 * Real.pi) • y) := by
    rw [← integral_const_mul]
    congr 1 with y
    change Complex.exp ((2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) * Complex.I) •
      ((((2 * Real.pi) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * f ((2 * Real.pi) • y)) = _
    rw [smul_eq_mul, mul_left_comm]
    congr 2
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
  rw [hcongr]
  have hchg : ∫ y : V, Complex.exp (Complex.I * ⟪(2 * Real.pi) • y, x⟫_ℝ) *
        f ((2 * Real.pi) • y) =
      ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ •
        ∫ ξ : V, Complex.exp (Complex.I * ⟪ξ, x⟫_ℝ) * f ξ :=
    Measure.integral_comp_smul_of_nonneg volume
      (fun ξ => Complex.exp (Complex.I * ⟪ξ, x⟫_ℝ) * f ξ) (2 * Real.pi) (hR := hpi.le)
  rw [hchg, Complex.real_smul, ← mul_assoc]
  unfold physFourierInvFun
  congr 1
  · rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]
    congr 1; ring
  · congr 1 with ξ
    rw [real_inner_comm ξ x]

/-- For `f ∈ L¹ ∩ L²`, `physFourier V f` equals the pointwise integral `physFourierFun f` a.e. -/
theorem physFourier_coeFn_of_integrable (f : L2 V) (hf : Integrable (f : V → ℂ) volume) :
    (physFourier V f : V → ℂ) =ᵐ[volume] physFourierFun f := by
  have hF_eq : physFourierFun f =
      fun ξ => (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 (f : V → ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; exact physFourierFun_eq_fourier (f : V → ℂ) ξ
  have hF_cont : Continuous (physFourierFun f) := by
    rw [hF_eq]
    have hfc : Continuous (𝓕 (f : V → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
    exact continuous_const.mul (hfc.comp (continuous_const_smul _))
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (physFourier V f)).locallyIntegrable (by norm_num))
    hF_cont.locallyIntegrable ?_
  intro g g_smth g_cpt
  have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let gs : 𝓢(V, ℂ) := hg1.toSchwartzMap hg2
  have hgs_apply : ∀ x, gs x = (g x : ℂ) := fun _ => rfl
  have hstar_gs : ∀ x, star (gs x) = (g x : ℂ) := fun x => by simp [hgs_apply]
  have hlhs : ∫ ξ : V, g ξ • (physFourier V f) ξ =
      ⟪gs.toLp 2 volume, physFourier V f⟫_ℂ := by
    rw [L2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp gs 2 volume] with ξ hξ
    rw [hξ, hstar_gs, Complex.real_smul]
  rw [hlhs, show ⟪gs.toLp 2 volume, physFourier V f⟫_ℂ = ⟪physFourierInv V (gs.toLp 2 volume), f⟫_ℂ
    from ((physFourier V).symm.inner_map_eq_flip (gs.toLp 2 volume) f).symm,
    L2_inner_eq_integral_mul]
  have h1 : ∫ x : V, star ((physFourierInv V (gs.toLp 2 volume)) x) * f x =
      ∫ x : V, star (physFourierInvFun gs x) * f x := by
    apply integral_congr_ae
    filter_upwards [physFourierInv_schwartz_coeFn gs] with x hx
    rw [hx]
  rw [h1]
  have hswap : ∫ ξ : V, (g ξ : ℂ) *
      (∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f x) =
      ∫ x : V, (∫ ξ : V, (g ξ : ℂ) * Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)) * f x := by
    calc
      _ = ∫ ξ : V, ∫ x : V, (g ξ : ℂ) * (Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f x) := by
        congr 1 with ξ; rw [integral_const_mul]
      _ = ∫ x : V, ∫ ξ : V, (g ξ : ℂ) * (Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f x) := by
        apply integral_integral_swap
        have hdom : Integrable (fun p : V × V => ‖(g p.1 : ℂ)‖ * ‖f p.2‖)
            (volume.prod volume) := gs.integrable.norm.mul_prod hf.norm
        refine hdom.mono' ?_ ?_
        · exact (gs.continuous.comp continuous_fst).aestronglyMeasurable.mul
            ((Complex.continuous_exp.comp (continuous_const.mul
              (continuous_ofReal.comp
                (continuous_snd.inner continuous_fst)))).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable f).comp_snd)
        · filter_upwards with p
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul]
          have hnorm_e : ‖Complex.exp (-Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [hnorm_e, one_mul]
      _ = _ := by
        congr 1 with x; rw [← integral_mul_const]; congr 1 with ξ; ring
  have hrhs : ∫ ξ : V, g ξ • physFourierFun f ξ =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : V, (g ξ : ℂ) * (∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f x) := by
    unfold physFourierFun
    simp_rw [Complex.real_smul, mul_left_comm (g _ : ℂ)]
    rw [integral_const_mul]
  rw [hrhs, hswap]
  unfold physFourierInvFun
  rw [show (∫ x : V, star ((((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
      ∫ ξ : V, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * gs ξ) * f x) =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : V, star (∫ ξ : V, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * gs ξ) * f x by
    rw [← integral_const_mul]; congr 1 with x
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring]
  congr 1
  congr 1 with x
  congr 1
  rw [Complex.star_def, ← integral_conj]
  congr 1 with ξ
  rw [map_mul, ← Complex.exp_conj, hgs_apply]
  simp [mul_comm]

/-- For `f ∈ L¹ ∩ L²`, `physFourierInv V f` equals `physFourierInvFun f` a.e. -/
theorem physFourierInv_coeFn_of_integrable (f : L2 V) (hf : Integrable (f : V → ℂ) volume) :
    (physFourierInv V f : V → ℂ) =ᵐ[volume] physFourierInvFun f := by
  have hF_eq : physFourierInvFun f =
      fun x => (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕⁻ (f : V → ℂ)) ((2 * Real.pi)⁻¹ • x) := by
    ext x; exact physFourierInvFun_eq_fourierInv (f : V → ℂ) x
  have hF_cont : Continuous (physFourierInvFun f) := by
    rw [hF_eq]
    have hinv_eq : (𝓕⁻ (f : V → ℂ)) = fun y => (𝓕 (f : V → ℂ)) (-y) := by
      ext y; exact Real.fourierInv_eq_fourier_neg (f : V → ℂ) y
    rw [hinv_eq]
    have hfc : Continuous (𝓕 (f : V → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
    exact continuous_const.mul ((hfc.comp continuous_neg).comp (continuous_const_smul _))
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (physFourierInv V f)).locallyIntegrable (by norm_num))
    hF_cont.locallyIntegrable ?_
  intro g g_smth g_cpt
  have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let gs : 𝓢(V, ℂ) := hg1.toSchwartzMap hg2
  have hgs_apply : ∀ x, gs x = (g x : ℂ) := fun _ => rfl
  have hstar_gs : ∀ x, star (gs x) = (g x : ℂ) := fun x => by simp [hgs_apply]
  have hlhs : ∫ x : V, g x • (physFourierInv V f) x =
      ⟪gs.toLp 2 volume, physFourierInv V f⟫_ℂ := by
    rw [L2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp gs 2 volume] with x hx
    rw [hx, hstar_gs, Complex.real_smul]
  rw [hlhs, show ⟪gs.toLp 2 volume, physFourierInv V f⟫_ℂ = ⟪physFourier V (gs.toLp 2 volume), f⟫_ℂ
    from ((physFourier V).inner_map_eq_flip (gs.toLp 2 volume) f).symm,
    L2_inner_eq_integral_mul]
  have h1 : ∫ ξ : V, star ((physFourier V (gs.toLp 2 volume)) ξ) * f ξ =
      ∫ ξ : V, star (physFourierFun gs ξ) * f ξ := by
    apply integral_congr_ae
    filter_upwards [physFourier_schwartz_coeFn gs] with ξ hξ
    rw [hξ]
  rw [h1]
  have hswap : ∫ x : V, (g x : ℂ) *
      (∫ ξ : V, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * f ξ) =
      ∫ ξ : V, (∫ x : V, (g x : ℂ) * Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ)) * f ξ := by
    calc
      _ = ∫ x : V, ∫ ξ : V, (g x : ℂ) * (Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * f ξ) := by
        congr 1 with x; rw [integral_const_mul]
      _ = ∫ ξ : V, ∫ x : V, (g x : ℂ) * (Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * f ξ) := by
        apply integral_integral_swap
        have hdom : Integrable (fun p : V × V => ‖(g p.1 : ℂ)‖ * ‖f p.2‖)
            (volume.prod volume) := gs.integrable.norm.mul_prod hf.norm
        refine hdom.mono' ?_ ?_
        · exact (gs.continuous.comp continuous_fst).aestronglyMeasurable.mul
            ((Complex.continuous_exp.comp (continuous_const.mul
              (continuous_ofReal.comp
                (continuous_fst.inner continuous_snd)))).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable f).comp_snd)
        · filter_upwards with p
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul]
          have hnorm_e : ‖Complex.exp (Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [hnorm_e, one_mul]
      _ = _ := by
        congr 1 with ξ; rw [← integral_mul_const]; congr 1 with x; ring
  have hrhs : ∫ x : V, g x • physFourierInvFun f x =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : V, (g x : ℂ) * (∫ ξ : V, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * f ξ) := by
    unfold physFourierInvFun
    simp_rw [Complex.real_smul, mul_left_comm (g _ : ℂ)]
    rw [integral_const_mul]
  rw [hrhs, hswap]
  unfold physFourierFun
  rw [show (∫ ξ : V, star ((((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * gs x) * f ξ) =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : V, star (∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * gs x) * f ξ by
    rw [← integral_const_mul]; congr 1 with ξ
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring]
  congr 1
  congr 1 with ξ
  congr 1
  rw [Complex.star_def, ← integral_conj]
  congr 1 with x
  rw [map_mul, ← Complex.exp_conj, hgs_apply]
  simp [mul_comm]

/-! ### Translation, modulation, and their Fourier intertwining laws -/

/-- Translation unitary `(shiftL2 q ψ)(x) = ψ(x - q)` on `L2 V`. -/
def shiftL2 (q : V) : L2 V ≃ₗᵢ[ℂ] L2 V :=
  { toFun := Lp.compMeasurePreserving (fun x => x - q) (measurePreserving_sub_right volume q)
    invFun := Lp.compMeasurePreserving (fun x => x + q) (measurePreserving_add_right volume q)
    map_add' := fun f g => by
      apply L2_ext_ae
      have hmp := measurePreserving_sub_right volume q
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (f + g) hmp,
        Lp.coeFn_add (Lp.compMeasurePreserving (fun x => x - q) hmp f)
          (Lp.compMeasurePreserving (fun x => x - q) hmp g),
        Lp.coeFn_compMeasurePreserving f hmp,
        Lp.coeFn_compMeasurePreserving g hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with x hx1 hx2 hx3 hx4 hx5
      dsimp only [Function.comp_apply] at hx1 hx5 ⊢
      rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5]
      rfl
    map_smul' := fun c f => by
      apply L2_ext_ae
      have hmp := measurePreserving_sub_right volume q
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (c • f) hmp,
        Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x => x - q) hmp f),
        Lp.coeFn_compMeasurePreserving f hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with x hx1 hx2 hx3 hx4
      dsimp only [Function.comp_apply, RingHom.id_apply] at hx1 hx4 ⊢
      rw [hx1, hx2, Pi.smul_apply, hx3, hx4]
      rfl
    left_inv := fun f => by
      apply L2_ext_ae
      have hmp1 := measurePreserving_sub_right volume q
      have hmp2 := measurePreserving_add_right volume q
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (fun x => x - q) hmp1 f) hmp2,
        hmp2.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp1)]
        with x hx1 hx2
      dsimp only [Function.comp_apply] at hx1 hx2
      rw [hx1, hx2, add_sub_cancel_right]
    right_inv := fun f => by
      apply L2_ext_ae
      have hmp1 := measurePreserving_sub_right volume q
      have hmp2 := measurePreserving_add_right volume q
      filter_upwards [
        Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (fun x => x + q) hmp2 f) hmp1,
        hmp1.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp2)]
        with x hx1 hx2
      dsimp only [Function.comp_apply] at hx1 hx2
      rw [hx1, hx2, sub_add_cancel]
    norm_map' := fun f =>
      Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume q) }

theorem shiftL2_coeFn (q : V) (f : L2 V) :
    (shiftL2 q f : V → ℂ) =ᵐ[volume] fun x => f (x - q) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume q)

theorem shiftL2_zero : shiftL2 (0 : V) = LinearIsometryEquiv.refl ℂ (L2 V) := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [shiftL2_coeFn (0 : V) f] with x hx
  rw [hx, sub_zero]; rfl

theorem shiftL2_add (q₁ q₂ : V) (f : L2 V) :
    shiftL2 (q₁ + q₂) f = shiftL2 q₁ (shiftL2 q₂ f) := by
  apply L2_ext_ae
  have hmp := measurePreserving_sub_right volume q₁
  filter_upwards [shiftL2_coeFn (q₁ + q₂) f,
    shiftL2_coeFn q₁ (shiftL2 q₂ f),
    hmp.quasiMeasurePreserving.ae_eq_comp (shiftL2_coeFn q₂ f)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [hx1, hx2, hx3, sub_sub]

theorem shiftL2_symm (q : V) : (shiftL2 q).symm = shiftL2 (-q) := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume q),
    shiftL2_coeFn (-q) f] with x hx1 hx2
  rw [hx2, sub_neg_eq_add]; exact hx1

/-- Strong continuity of phase-space translations `q ↦ shiftL2 q ψ`. -/
theorem continuous_shiftL2 (ψ : L2 V) : Continuous fun q : V => shiftL2 q ψ := by
  have hg : Continuous fun q : V =>
      (⟨fun x : V => x - q, continuous_id.sub continuous_const⟩ : C(V, V)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)
  exact (continuous_const (y := ψ)).compMeasurePreservingLp hg
    (fun q => measurePreserving_sub_right volume q) ENNReal.ofNat_ne_top

/-- Modulation unitary `(modL2 p ψ)(x) = e^{i ⟪p, x⟫} ψ(x)` on `L2 V`. -/
def modL2 (p : V) : L2 V ≃ₗᵢ[ℂ] L2 V :=
  mulPhaseL2 (fun x => Complex.exp (Complex.I * ⟪p, x⟫_ℝ))
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
    (fun x => by rw [Complex.norm_exp]; simp)

theorem modL2_coeFn (p : V) (f : L2 V) :
    (modL2 p f : V → ℂ) =ᵐ[volume] fun x => Complex.exp (Complex.I * ⟪p, x⟫_ℝ) * f x :=
  mulPhaseL2_coeFn _ _ _ f

theorem modL2_zero : modL2 (0 : V) = LinearIsometryEquiv.refl ℂ (L2 V) := by
  ext f : 1
  apply L2_ext_ae
  filter_upwards [modL2_coeFn (0 : V) f] with x hx
  rw [hx]; simp

theorem modL2_add (p₁ p₂ : V) (f : L2 V) :
    modL2 (p₁ + p₂) f = modL2 p₁ (modL2 p₂ f) := by
  apply L2_ext_ae
  filter_upwards [modL2_coeFn (p₁ + p₂) f,
    modL2_coeFn p₁ (modL2 p₂ f),
    modL2_coeFn p₂ f] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ← mul_assoc, ← Complex.exp_add, inner_add_left]
  push_cast; ring_nf

theorem modL2_symm (p : V) : (modL2 p).symm = modL2 (-p) := by
  ext f : 1
  apply L2_ext_ae
  change ((mulPhaseL2 (fun x : V => Complex.exp (Complex.I * ⟪p, x⟫_ℝ)) _ _).symm f : V → ℂ)
    =ᵐ[volume] (modL2 (-p) f : V → ℂ)
  rw [mulPhaseL2_symm]
  filter_upwards [
    mulPhaseL2_coeFn (fun x : V => star (Complex.exp (Complex.I * ⟪p, x⟫_ℝ))) _ _ f,
    modL2_coeFn (-p) f] with x hx1 hx2
  rw [hx1, hx2, Complex.star_def, ← Complex.exp_conj, inner_neg_left]
  simp

/-- Strong continuity of phase-space modulations `p ↦ modL2 p ψ`. -/
theorem continuous_modL2 (ψ : L2 V) : Continuous fun p : V => modL2 p ψ := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun p : V => ‖modL2 p ψ - modL2 p₀ ψ‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    have heq : (fun p : V => ‖modL2 p ψ - modL2 p₀ ψ‖ ^ 2) =
        fun p : V => ∫ x : V, ‖(Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ)) * ψ x‖ ^ 2 := by
      ext p
      rw [L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (modL2 p ψ) (modL2 p₀ ψ),
        modL2_coeFn p ψ, modL2_coeFn p₀ ψ] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, ← sub_mul]
    rw [heq]
    have hint_norm : Integrable (fun x : V => 4 * ‖ψ x‖ ^ 2) volume :=
      (Lp.memLp ψ).norm.integrable_sq.const_mul 4
    have hzero : (0 : ℝ) = ∫ _ : V, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖ψ x‖ ^ 2) ?_ ?_
      hint_norm ?_
    · filter_upwards with p
      have hc : Continuous fun x : V => Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ) := by fun_prop
      exact ((hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)).norm).pow 2
    · filter_upwards with p
      filter_upwards with x
      rw [norm_mul, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hbd : ‖Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ)‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (Complex.I * ⟪p, x⟫_ℝ)‖ +
              ‖Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by simp [Complex.norm_exp]
          _ = 2 := by norm_num
      have hsqbd : ‖Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ))]
      gcongr
    · filter_upwards with x
      have hc : Continuous fun p : V => ‖(Complex.exp (Complex.I * ⟪p, x⟫_ℝ) -
          Complex.exp (Complex.I * ⟪p₀, x⟫_ℝ)) * ψ x‖ ^ 2 := by fun_prop
      simpa using hc.continuousAt.tendsto (x := p₀)
  have hsqrt : Tendsto (fun p : V => Real.sqrt (‖modL2 p ψ - modL2 p₀ ψ‖ ^ 2)) (𝓝 p₀) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun p => Real.sqrt_sq (norm_nonneg _)

/-- Commutation between translation and modulation (Weyl braiding). -/
theorem modL2_comp_shiftL2 (p q : V) (ψ : L2 V) :
    modL2 p (shiftL2 q ψ) =
      Complex.exp (Complex.I * ⟪p, q⟫_ℝ) • shiftL2 q (modL2 p ψ) := by
  apply L2_ext_ae
  have hmp := measurePreserving_sub_right volume q
  filter_upwards [modL2_coeFn p (shiftL2 q ψ),
    shiftL2_coeFn q ψ,
    Lp.coeFn_smul (Complex.exp (Complex.I * ⟪p, q⟫_ℝ)) (shiftL2 q (modL2 p ψ)),
    shiftL2_coeFn q (modL2 p ψ),
    hmp.quasiMeasurePreserving.ae_eq_comp (modL2_coeFn p ψ)] with x hx1 hx2 hx3 hx4 hx5
  dsimp only [Function.comp_apply] at hx5
  rw [hx1, hx2, hx3, Pi.smul_apply, smul_eq_mul, hx4, hx5, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right]; push_cast; ring

/-- `physFourier` intertwines translation with modulation: `ℱ (T_q ψ) = M_{-q} (ℱ ψ)`. -/
theorem physFourier_comp_shiftL2 (q : V) (ψ : L2 V) :
    physFourier V (shiftL2 q ψ) = modL2 (-q) (physFourier V ψ) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hdense.induction_on (p := fun u => physFourier V (shiftL2 q u) =
      modL2 (-q) (physFourier V u)) ψ ?_ ?_
  · exact isClosed_eq
      ((physFourier V).continuous.comp (shiftL2 q).continuous)
      ((modL2 (-q)).continuous.comp (physFourier V).continuous)
  intro f
  have hsh_ae : (shiftL2 q (f.toLp 2 volume) : V → ℂ) =ᵐ[volume] fun x => f (x - q) := by
    filter_upwards [shiftL2_coeFn q (f.toLp 2 volume),
      (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp
        (SchwartzMap.coeFn_toLp f 2 volume)] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2]
  have hfs_int : Integrable (shiftL2 q (f.toLp 2 volume) : V → ℂ) volume :=
    (f.integrable.comp_sub_right q).congr hsh_ae.symm
  apply L2_ext_ae
  filter_upwards [physFourier_coeFn_of_integrable (shiftL2 q (f.toLp 2 volume)) hfs_int,
    modL2_coeFn (-q) (physFourier V (f.toLp 2 volume)),
    physFourier_schwartz_coeFn f] with ξ hξ1 hξ2 hξ3
  change ((physFourier V (shiftL2 q (f.toLp 2 volume))) ξ) =
    ((modL2 (-q) (physFourier V (f.toLp 2 volume))) ξ)
  rw [hξ1, hξ2, hξ3]
  unfold physFourierFun
  rw [mul_left_comm (Complex.exp _)]
  congr 1
  have hcongr : ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * (shiftL2 q (f.toLp 2 volume)) x =
      ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f (x - q) := by
    apply integral_congr_ae
    filter_upwards [hsh_ae] with x hx; rw [hx]
  rw [hcongr]
  have hchg : ∫ x : V, Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ) * f (x - q) =
      ∫ y : V, Complex.exp (-Complex.I * ⟪y + q, ξ⟫_ℝ) * f y := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : V => Complex.exp (-Complex.I * ⟪y + q, ξ⟫_ℝ) * f y) q
    simpa [sub_add_cancel] using h
  rw [hchg, ← integral_const_mul]
  congr 1 with y
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, inner_neg_left]
  push_cast; ring

/-- `physFourier` intertwines modulation with translation: `ℱ (M_p ψ) = T_p (ℱ ψ)`. -/
theorem physFourier_comp_modL2 (p : V) (ψ : L2 V) :
    physFourier V (modL2 p ψ) = shiftL2 p (physFourier V ψ) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hdense.induction_on (p := fun u => physFourier V (modL2 p u) =
      shiftL2 p (physFourier V u)) ψ ?_ ?_
  · exact isClosed_eq
      ((physFourier V).continuous.comp (modL2 p).continuous)
      ((shiftL2 p).continuous.comp (physFourier V).continuous)
  intro f
  have hfm_ae : (modL2 p (f.toLp 2 volume) : V → ℂ) =ᵐ[volume]
      fun x => Complex.exp (Complex.I * ⟪p, x⟫_ℝ) * f x := by
    filter_upwards [modL2_coeFn p (f.toLp 2 volume),
      SchwartzMap.coeFn_toLp f 2 volume] with x hx1 hx2
    rw [hx1, hx2]
  have hfm_int : Integrable (modL2 p (f.toLp 2 volume) : V → ℂ) volume := by
    refine (f.integrable.norm.mono' ?_ ?_).congr hfm_ae.symm
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
        f.continuous.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, show ‖Complex.exp (Complex.I * (⟪p, x⟫_ℝ : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp, one_mul]
  apply L2_ext_ae
  filter_upwards [physFourier_coeFn_of_integrable (modL2 p (f.toLp 2 volume)) hfm_int,
    shiftL2_coeFn p (physFourier V (f.toLp 2 volume)),
    (measurePreserving_sub_right volume p).quasiMeasurePreserving.ae_eq_comp
      (physFourier_schwartz_coeFn f)] with ξ hξ1 hξ2 hξ3
  dsimp only [Function.comp_apply] at hξ3
  change ((physFourier V (modL2 p (f.toLp 2 volume))) ξ) =
    ((shiftL2 p (physFourier V (f.toLp 2 volume))) ξ)
  rw [hξ1, hξ2, hξ3]
  unfold physFourierFun
  congr 1
  apply integral_congr_ae
  filter_upwards [hfm_ae] with x hx
  rw [hx, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm p x]
  push_cast; ring

theorem physFourierInv_comp_shiftL2 (q : V) (ψ : L2 V) :
    physFourierInv V (shiftL2 q ψ) = modL2 q (physFourierInv V ψ) := by
  apply (physFourier V).injective
  rw [physFourierInv, (physFourier V).apply_symm_apply, physFourier_comp_modL2,
    (physFourier V).apply_symm_apply]

theorem physFourierInv_comp_modL2 (p : V) (ψ : L2 V) :
    physFourierInv V (modL2 p ψ) = shiftL2 (-p) (physFourierInv V ψ) := by
  apply (physFourier V).injective
  rw [physFourierInv, (physFourier V).apply_symm_apply, physFourier_comp_shiftL2, neg_neg,
    (physFourier V).apply_symm_apply]

/-! ### Normalized Gaussian ground state -/

/-- Pointwise normalized Gaussian ground state `g₀(x) = π^{-n/4} e^{-‖x‖²/2}`. -/
def gaussGroundFun (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) : ℂ :=
  ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(‖x‖ ^ 2 : ℂ) / 2)

theorem integrable_gaussGroundFun : Integrable (gaussGroundFun V) volume := by
  unfold gaussGroundFun
  have h1 : Integrable (fun x : V => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : V)
  refine (h1.const_mul (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ))).congr ?_
  filter_upwards with x
  congr 2; ring

theorem memLp_gaussGroundFun : MemLp (gaussGroundFun V) 2 volume := by
  have hsq : Integrable (fun x : V => ‖gaussGroundFun V x‖ ^ 2) volume := by
    unfold gaussGroundFun
    have h1 : Integrable (fun x : V => Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)) volume := by
      have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := V) (b := (1 : ℂ)) (by norm_num) 0 (0 : V)
      refine hc.norm.congr ?_
      filter_upwards with x
      rw [Complex.norm_exp]
      congr 1
      norm_cast
      ring
    refine (h1.const_mul ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4)) ^ 2)).congr ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, Complex.norm_exp]
    congr 1
    have hre : (-(‖x‖ ^ 2 : ℂ) / 2).re = -(‖x‖ ^ 2) / 2 := by norm_cast
    rw [hre, ← Real.exp_nat_mul]
    congr 1; ring
  exact (memLp_two_iff_integrable_sq_norm integrable_gaussGroundFun.aestronglyMeasurable).mpr hsq

/-- Normalized Gaussian ground state `g₀ ∈ L²(V)`. -/
def gaussGround (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : L2 V :=
  (memLp_gaussGroundFun (V := V)).toLp (gaussGroundFun V)

theorem gaussGround_coeFn : (gaussGround V : V → ℂ) =ᵐ[volume] gaussGroundFun V :=
  MemLp.coeFn_toLp (memLp_gaussGroundFun (V := V))

theorem integrable_gaussGround : Integrable (gaussGround V : V → ℂ) volume :=
  integrable_gaussGroundFun.congr gaussGround_coeFn.symm

/-- Exact unit normalization `‖gaussGround V‖ = 1`. -/
theorem norm_gaussGround : ‖gaussGround V‖ = 1 := by
  have hsq : ‖gaussGround V‖ ^ 2 = 1 := by
    rw [L2_norm_sq_eq_integral]
    have hcongr : ∫ x : V, ‖(gaussGround V) x‖ ^ 2 =
        ∫ x : V, (Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 2)) * Real.exp (-1 * ‖x‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [gaussGround_coeFn (V := V)] with x hx
      rw [hx]
      unfold gaussGroundFun
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, Complex.norm_exp]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
      · have hre : (-(‖x‖ ^ 2 : ℂ) / 2).re = -(‖x‖ ^ 2) / 2 := by norm_cast
        rw [hre, ← Real.exp_nat_mul]; congr 1; ring
    rw [hcongr, integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (b := 1) one_pos, div_one,
      ← Real.rpow_add Real.pi_pos]
    convert Real.rpow_zero Real.pi
    ring
  nlinarith [norm_nonneg (gaussGround V)]

/-- The Gaussian ground state is a fixed point of the physics-normalized Fourier transform. -/
theorem physFourier_gaussGround : physFourier V (gaussGround V) = gaussGround V := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  apply L2_ext_ae
  filter_upwards [physFourier_coeFn_of_integrable (gaussGround V) integrable_gaussGround,
    gaussGround_coeFn (V := V)] with ξ hξ1 hξ2
  rw [hξ1, hξ2, physFourierFun_eq_fourier]
  have hcongr : (𝓕 (gaussGround V : V → ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
      (𝓕 (gaussGroundFun V)) ((2 * Real.pi)⁻¹ • ξ) := by
    rw [Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [gaussGround_coeFn (V := V)] with x hx; rw [hx]
  rw [hcongr]
  have hfg : gaussGroundFun V =
      fun x : V => ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) := by
    ext x; unfold gaussGroundFun; congr 2; ring
  rw [hfg, show (𝓕 fun x : V => ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))) =
      fun w => ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        (𝓕 fun x : V => Complex.exp (-(1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))) w from by
      ext w; rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
      congr 1 with x; rw [smul_eq_mul, smul_eq_mul]; ring]
  dsimp only
  rw [fourier_gaussian_innerProductSpace (b := (1 / 2 : ℂ)) (by norm_num)]
  have hnorm_smul : (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 =
      ((2 * Real.pi)⁻¹ : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 := by
    have hr : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    exact_mod_cast hr
  have hexp : -↑Real.pi ^ 2 * (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 / (1 / 2 : ℂ) =
      -(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 := by
    rw [hnorm_smul]
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp [hpiC]
  rw [hexp]
  have hcoeff : (((2 * Real.pi : ℝ) : ℂ) ^ (-(Module.finrank ℝ V : ℝ) / 2 : ℂ)) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) = 1 := by
    have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, ← Complex.cpow_add _ _ (by exact_mod_cast h2pi.ne')]
    convert Complex.cpow_zero ((2 * Real.pi : ℝ) : ℂ)
    push_cast; ring
  calc
    (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
      (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2)))
    = (((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ)) *
        ((((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (Module.finrank ℝ V / 2 : ℂ))) *
        Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by ring
    _ = ((Real.pi ^ (-(Module.finrank ℝ V : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
      have hcast : (((2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) =
          (((2 * Real.pi : ℝ) : ℂ) ^ (-(Module.finrank ℝ V : ℝ) / 2 : ℂ)) := by
        rw [Complex.ofReal_cpow h2pi.le]; push_cast; rfl
      rw [hcast, hcoeff, mul_one]

theorem physFourierInv_gaussGround : physFourierInv V (gaussGround V) = gaussGround V := by
  apply (physFourier V).injective
  rw [physFourierInv, (physFourier V).apply_symm_apply, physFourier_gaussGround]

end PhysFourier

end BotgeQuantum2Lean.PhaseSpace
