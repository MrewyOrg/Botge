/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.WignerTransform
public import BotgeQuantum2Lean.PhaseSpace.Metaplectic
public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi

/-!
# Semiclassical Weyl Quantization, Grossmann–Royer Operators, and Metaplectic Covariance

Constructs semiclassical Weyl quantization `Op_ℏ^w(a)` on `L²(ℝⁿ)` via Bochner integration
against the unitary, self-adjoint, involutive Grossmann–Royer reflection operators
`Π(z) = W(2z) R`:

* `semiclassicalScale n h hh`: unitary dilation `U_h : L²(ℝⁿ) ≃ₗᵢ[ℂ] L²(ℝⁿ)` intertwining
  `ℏ = 1` and general `ℏ > 0`.
* `wignerH n h hh ψ φ z`: semiclassical cross-Wigner transform with exact Moyal orthogonality
  (`wignerH_moyal`), Hermitian symmetry (`wignerH_star`), and pointwise bound (`wignerH_norm_le`).
* `grossmannRoyer n z`: self-adjoint unitary involution with exact product formula
  `grossmannRoyer_comp` and Wigner pairing `inner_grossmannRoyer_eq_wigner`.
* `weylOp1`, `weylOpH`: Bochner-integral Weyl quantization for `a ∈ L¹(ℝ^{2n})`, with Wigner
  pairing, adjoint / real self-adjointness, `L¹` and `L²` (Hilbert–Schmidt) norm bounds.
* `sympFourier` and `weylOp1_eq_sympFourier_integral`: symplectic Fourier representation giving
  the `L¹` symplectic-Fourier operator norm bound.
* `weylOpH_schwartz_coeFn`: exact oscillatory-integral formula on Schwartz data.
* `weylOp1_metaplectic`: exact metaplectic covariance `U_M Op_1^w(a) U_M^* = Op_1^w(a ∘ S_M^{-1})`.
* `thm_weyl_quantization`: Lecture 10 capstone (`thm:q2-weyl-quantization`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators SchwartzMap
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

local instance instIsAddHaarMeasurePhase (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

/-- Pointwise complex conjugation preserves integrability of complex-valued functions. -/
theorem integrable_star_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : Integrable f μ) : Integrable (star ∘ f) μ :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun z => by simp)

/-! ### Semiclassical scaling and semiclassical cross-Wigner transform -/

section WignerH

/-- Unitary semiclassical dilation `(U_h ψ)(x) = h^{-n/4} ψ(h^{-1/2} x)` on `L²(ℝⁿ)`. -/
def semiclassicalScale (n : ℕ) (h : ℝ) (hh : 0 < h) : L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n) :=
  scaleL2 (Real.sqrt h) (Real.sqrt_pos.mpr hh).ne'

/-- Semiclassical cross-Wigner transform:
`W_ℏ(ψ, φ)(z) = ℏ^{-n} W(U_ℏ^* ψ, U_ℏ^* φ)(ℏ^{-1/2} z)`. -/
def wignerH (n : ℕ) (h : ℝ) (hh : 0 < h) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) : ℂ :=
  (((h⁻¹ ^ n : ℝ) : ℂ)) *
    wignerTransform ((semiclassicalScale n h hh).symm ψ) ((semiclassicalScale n h hh).symm φ)
      ((Real.sqrt h)⁻¹ • z)

theorem wignerH_norm_le (n : ℕ) (h : ℝ) (hh : 0 < h) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) :
    ‖wignerH n h hh ψ φ z‖ ≤ (Real.pi * h)⁻¹ ^ n * ‖ψ‖ * ‖φ‖ := by
  unfold wignerH
  have hwt := wignerTransform_norm_le ((semiclassicalScale n h hh).symm ψ)
    ((semiclassicalScale n h hh).symm φ) ((Real.sqrt h)⁻¹ • z)
  rw [finrank_euclideanSpace_fin, (semiclassicalScale n h hh).symm.norm_map,
    (semiclassicalScale n h hh).symm.norm_map] at hwt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc h⁻¹ ^ n * ‖wignerTransform _ _ _‖
      ≤ h⁻¹ ^ n * (Real.pi⁻¹ ^ n * ‖ψ‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = (Real.pi * h)⁻¹ ^ n * ‖ψ‖ * ‖φ‖ := by
        rw [mul_inv_rev, mul_pow]; ring

theorem continuous_wignerH (n : ℕ) (h : ℝ) (hh : 0 < h) (ψ φ : L2 (Rn n)) :
    Continuous (wignerH n h hh ψ φ) := by
  unfold wignerH
  exact continuous_const.mul
    ((continuous_wignerTransform _ _).comp (continuous_const_smul _))

theorem wignerH_star (n : ℕ) (h : ℝ) (hh : 0 < h) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) :
    star (wignerH n h hh ψ φ z) = wignerH n h hh φ ψ z := by
  unfold wignerH
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    wignerTransform_star, mul_comm]

theorem wignerH_moyal (n : ℕ) (h : ℝ) (hh : 0 < h) (ψ₁ φ₁ ψ₂ φ₂ : L2 (Rn n)) :
    Integrable (fun z : Rn n × Rn n =>
      star (wignerH n h hh ψ₁ φ₁ z) * wignerH n h hh ψ₂ φ₂ z) volume ∧
    ∫ z : Rn n × Rn n, star (wignerH n h hh ψ₁ φ₁ z) * wignerH n h hh ψ₂ φ₂ z =
      (((2 * Real.pi * h)⁻¹ ^ n : ℝ) : ℂ) * ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₂, φ₁⟫_ℂ := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hm := wignerTransform_moyal
    ((semiclassicalScale n h hh).symm ψ₁) ((semiclassicalScale n h hh).symm φ₁)
    ((semiclassicalScale n h hh).symm ψ₂) ((semiclassicalScale n h hh).symm φ₂)
  rw [finrank_euclideanSpace_fin,
    (semiclassicalScale n h hh).symm.inner_map_map,
    (semiclassicalScale n h hh).symm.inner_map_map] at hm
  have hrew : (fun z : Rn n × Rn n =>
      star (wignerH n h hh ψ₁ φ₁ z) * wignerH n h hh ψ₂ φ₂ z) =
      fun z => ((h⁻¹ ^ n * h⁻¹ ^ n : ℝ) : ℂ) *
        (star (wignerTransform ((semiclassicalScale n h hh).symm ψ₁)
            ((semiclassicalScale n h hh).symm φ₁) ((Real.sqrt h)⁻¹ • z)) *
         wignerTransform ((semiclassicalScale n h hh).symm ψ₂)
            ((semiclassicalScale n h hh).symm φ₂) ((Real.sqrt h)⁻¹ • z)) := by
    ext z; unfold wignerH
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hrew]
  have hint := (hm.1.comp_smul (inv_ne_zero hsh.ne')).const_mul ((h⁻¹ ^ n * h⁻¹ ^ n : ℝ) : ℂ)
  refine ⟨hint, ?_⟩
  rw [integral_const_mul]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun w : Rn n × Rn n =>
      star (wignerTransform ((semiclassicalScale n h hh).symm ψ₁)
        ((semiclassicalScale n h hh).symm φ₁) w) *
      wignerTransform ((semiclassicalScale n h hh).symm ψ₂)
        ((semiclassicalScale n h hh).symm φ₂) w)
    (Real.sqrt h)⁻¹ (hR := by positivity)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  have hjac : ((Real.sqrt h)⁻¹ ^ Module.finrank ℝ (Rn n × Rn n))⁻¹ = h ^ n := by
    rw [hfr, inv_pow, inv_inv, pow_mul, Real.sq_sqrt hh.le]
  rw [hsc, hjac, Complex.real_smul, hm.2, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1; congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hhn : h⁻¹ ^ n * h ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
  calc h⁻¹ ^ n * h⁻¹ ^ n * h ^ n * (2 * Real.pi)⁻¹ ^ n
      = h⁻¹ ^ n * (h⁻¹ ^ n * h ^ n) * (2 * Real.pi)⁻¹ ^ n := by ring
    _ = h⁻¹ ^ n * (2 * Real.pi)⁻¹ ^ n := by rw [hhn, mul_one]
    _ = (2 * Real.pi * h)⁻¹ ^ n := by rw [← mul_pow, mul_comm h⁻¹ _, ← mul_inv]
    _ = (2 * Real.pi * h)⁻¹ ^ n := rfl

theorem wignerH_one (n : ℕ) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n) :
    wignerH n 1 zero_lt_one ψ φ z = wignerTransform ψ φ z := by
  have hsc : semiclassicalScale n 1 zero_lt_one = LinearIsometryEquiv.refl ℂ (L2 (Rn n)) := by
    apply LinearIsometryEquiv.ext; intro u; apply L2_ext_ae
    filter_upwards [scaleL2_coeFn (Real.sqrt 1) (by simp) u] with x hx
    change (scaleL2 (Real.sqrt 1) _ u) x = u x
    rw [hx]; simp [Real.sqrt_one, one_smul]
  unfold wignerH
  rw [hsc]; simp [Real.sqrt_one]; rfl

end WignerH

/-! ### Grossmann–Royer phase-space reflection operators -/

section GrossmannRoyer

/-- The Grossmann–Royer reflection operator `Π(z) = W(2z) R` on `L²(ℝⁿ)`. -/
def grossmannRoyer (n : ℕ) (z : Rn n × Rn n) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  schrodingerOp ((2 : ℝ) • z) ∘L (parityL2 (Rn n)).toLinearIsometry.toContinuousLinearMap

theorem grossmannRoyer_apply (n : ℕ) (z : Rn n × Rn n) (ψ : L2 (Rn n)) :
    grossmannRoyer n z ψ = schrodingerOp ((2 : ℝ) • z) (parityL2 (Rn n) ψ) := rfl

theorem grossmannRoyer_norm (n : ℕ) (z : Rn n × Rn n) (ψ : L2 (Rn n)) :
    ‖grossmannRoyer n z ψ‖ = ‖ψ‖ := by
  rw [grossmannRoyer_apply, schrodingerOp_norm, (parityL2 (Rn n)).norm_map]

theorem norm_grossmannRoyer_le (n : ℕ) (z : Rn n × Rn n) : ‖grossmannRoyer n z‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun ψ => by rw [grossmannRoyer_norm, one_mul]

theorem grossmannRoyer_strongCont (n : ℕ) (ψ : L2 (Rn n)) :
    Continuous (fun z : Rn n × Rn n => grossmannRoyer n z ψ) :=
  (schrodingerOp_strongCont (parityL2 (Rn n) ψ)).comp (continuous_const_smul (2 : ℝ))

theorem parityL2_adjoint (n : ℕ) :
    ((parityL2 (Rn n)).toLinearIsometry.toContinuousLinearMap).adjoint =
      (parityL2 (Rn n)).toLinearIsometry.toContinuousLinearMap := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun u v => ?_
  rw [L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
  have hmp := Measure.measurePreserving_neg (volume : Measure (Rn n))
  have h1 : ∫ x : Rn n, star (parityL2 (Rn n) u x) * v x =
      ∫ x : Rn n, star (u (-x)) * v x :=
    integral_congr_ae ((parityL2_coeFn u).mono fun x hx => by simp [hx])
  have h2 : ∫ x : Rn n, star (u x) * parityL2 (Rn n) v x =
      ∫ x : Rn n, star (u x) * v (-x) :=
    integral_congr_ae ((parityL2_coeFn v).mono fun x hx => by simp [hx])
  change ∫ x : Rn n, star (parityL2 (Rn n) u x) * v x =
    ∫ x : Rn n, star (u x) * parityL2 (Rn n) v x
  rw [h1, h2]
  have hneg := integral_neg_eq_self (μ := (volume : Measure (Rn n)))
    (fun x : Rn n => star (u (-x)) * v x)
  rw [← hneg]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp)

theorem grossmannRoyer_adjoint (n : ℕ) (z : Rn n × Rn n) :
    (grossmannRoyer n z).adjoint = grossmannRoyer n z := by
  unfold grossmannRoyer
  rw [adjoint_comp, schrodingerOp_adjoint, parityL2_adjoint]
  ext ψ : 1
  change parityL2 (Rn n) (schrodingerOp (-((2 : ℝ) • z)) ψ) =
    schrodingerOp ((2 : ℝ) • z) (parityL2 (Rn n) ψ)
  have h := parityL2_intertwine_weyl (-((2 : ℝ) • z)) ψ
  rw [schrodingerWeyl_op, schrodingerWeyl_op, neg_neg] at h
  exact h

theorem grossmannRoyer_comp (n : ℕ) (z₁ z₂ : Rn n × Rn n) :
    grossmannRoyer n z₁ ∘L grossmannRoyer n z₂ =
      Complex.exp (2 * Complex.I * (sympForm z₁ z₂ : ℂ)) •
        schrodingerOp ((2 : ℝ) • (z₁ - z₂)) := by
  ext ψ : 1
  change schrodingerOp ((2 : ℝ) • z₁)
      (parityL2 (Rn n) (schrodingerOp ((2 : ℝ) • z₂) (parityL2 (Rn n) ψ))) = _
  have h := parityL2_intertwine_weyl ((2 : ℝ) • z₂) (parityL2 (Rn n) ψ)
  rw [schrodingerWeyl_op, schrodingerWeyl_op, parityL2_apply_parityL2] at h
  rw [h]
  change (schrodingerOp ((2 : ℝ) • z₁) ∘L schrodingerOp (-((2 : ℝ) • z₂))) ψ = _
  rw [schrodingerOp_ccr, smul_apply]
  congr 1
  · congr 1
    rw [sympForm_neg_right, sympForm_smul_left, sympForm_smul_right]
    push_cast; ring
  · congr 1
    rw [smul_sub, sub_eq_add_neg]

theorem grossmannRoyer_comp_self (n : ℕ) (z : Rn n × Rn n) :
    grossmannRoyer n z ∘L grossmannRoyer n z = 1 := by
  rw [grossmannRoyer_comp, sympForm_self, sub_self, smul_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul]
  have h := (schrodingerWeyl (Rn n)).op_zero
  rw [schrodingerWeyl_op] at h
  exact h

theorem inner_grossmannRoyer_eq_wigner (n : ℕ) (z : Rn n × Rn n) (ψ φ : L2 (Rn n)) :
    (((Real.pi⁻¹ ^ n : ℝ) : ℂ)) * ⟪φ, grossmannRoyer n z ψ⟫_ℂ = wignerTransform ψ φ z := by
  have hw := wignerTransform_eq_parity_inner ψ φ z
  rw [finrank_euclideanSpace_fin, schrodingerWeyl_op] at hw
  rw [hw]; congr 1
  have hadj := eq_adjoint_iff (grossmannRoyer n z) (grossmannRoyer n z) |>.mp
    (grossmannRoyer_adjoint n z).symm φ ψ
  rw [← hadj]; rfl

end GrossmannRoyer

/-! ### Bochner-integral Weyl quantization `Op_1^w(a)` and `Op_ℏ^w(a)` -/

section WeylBochner

/-- Semiclassical Weyl quantization at `ℏ = 1` for integrable symbols `a ∈ L¹(ℝ^{2n})`:
`Op_1^w(a) ψ = π^{-n} ∫_{ℝ^{2n}} a(z) Π(z) ψ dz`. -/
def weylOp1 (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let c : ℝ := Real.pi⁻¹ ^ n
  have hint : ∀ ψ : L2 (Rn n), Integrable (fun z => a z • grossmannRoyer n z ψ) volume := fun ψ =>
    (ha.norm.mul_const ‖ψ‖).mono'
      (ha.aestronglyMeasurable.smul (grossmannRoyer_strongCont n ψ).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_smul, grossmannRoyer_norm])
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (c : ℂ) • ∫ z, a z • grossmannRoyer n z ψ
      map_add' := fun ψ₁ ψ₂ => by
        simp_rw [map_add, smul_add]
        rw [integral_add (hint ψ₁) (hint ψ₂), smul_add]
      map_smul' := fun r ψ => by
        simp only [RingHom.id_apply]
        have heq : (fun z => a z • grossmannRoyer n z (r • ψ)) =
            fun z => r • (a z • grossmannRoyer n z ψ) := by
          ext z; rw [map_smul, smul_comm]
        rw [heq, integral_smul, smul_comm] }
  L.mkContinuous (c * ∫ z, ‖a z‖) fun ψ => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ z, a z • grossmannRoyer n z ψ‖
        ≤ c * ∫ z, ‖a z • grossmannRoyer n z ψ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = c * ∫ z, ‖a z‖ * ‖ψ‖ := by
          congr 1; congr 1 with z; rw [norm_smul, grossmannRoyer_norm]
      _ = c * (∫ z, ‖a z‖) * ‖ψ‖ := by rw [integral_mul_const, mul_assoc]

theorem weylOp1_apply (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (ψ : L2 (Rn n)) :
    weylOp1 n a ha ψ = ((Real.pi⁻¹ ^ n : ℝ) : ℂ) • ∫ z, a z • grossmannRoyer n z ψ := rfl

theorem norm_weylOp1_le_L1 (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    ‖weylOp1 n a ha‖ ≤ Real.pi⁻¹ ^ n * ∫ z, ‖a z‖ :=
  opNorm_le_bound _
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) fun ψ => by
    rw [weylOp1_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc Real.pi⁻¹ ^ n * ‖∫ z, a z • grossmannRoyer n z ψ‖
        ≤ Real.pi⁻¹ ^ n * ∫ z, ‖a z • grossmannRoyer n z ψ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = Real.pi⁻¹ ^ n * ∫ z, ‖a z‖ * ‖ψ‖ := by
          congr 1; congr 1 with z; rw [norm_smul, grossmannRoyer_norm]
      _ = Real.pi⁻¹ ^ n * (∫ z, ‖a z‖) * ‖ψ‖ := by rw [integral_mul_const, mul_assoc]

theorem inner_weylOp1_eq_integral_wigner (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : Integrable a volume) (ψ φ : L2 (Rn n)) :
    ⟪φ, weylOp1 n a ha ψ⟫_ℂ = ∫ z, a z * wignerTransform ψ φ z := by
  have hint : Integrable (fun z => a z • grossmannRoyer n z ψ) volume :=
    (ha.norm.mul_const ‖ψ‖).mono'
      (ha.aestronglyMeasurable.smul (grossmannRoyer_strongCont n ψ).aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_smul, grossmannRoyer_norm])
  have hcomm : ⟪φ, ∫ z, a z • grossmannRoyer n z ψ⟫_ℂ =
      ∫ z, ⟪φ, a z • grossmannRoyer n z ψ⟫_ℂ :=
    ((innerSL ℂ φ).integral_comp_comm hint).symm
  rw [weylOp1_apply, inner_smul_right, hcomm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [inner_smul_right, ← inner_grossmannRoyer_eq_wigner]; ring

theorem weylOp1_adjoint (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    (weylOp1 n a ha).adjoint = weylOp1 n (star ∘ a) (integrable_star_comp ha) := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun φ ψ => ?_
  have hL : ⟪weylOp1 n (star ∘ a) (integrable_star_comp ha) φ, ψ⟫_ℂ =
      starRingEnd ℂ ⟪ψ, weylOp1 n (star ∘ a) (integrable_star_comp ha) φ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hL, inner_weylOp1_eq_integral_wigner, inner_weylOp1_eq_integral_wigner, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [Function.comp_apply]
  rw [← Complex.star_def, star_mul, star_star, wignerTransform_star, mul_comm]

theorem norm_weylOp1_le_L2 (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume)
    (ha2 : Integrable (fun z => ‖a z‖ ^ 2) volume) :
    ‖weylOp1 n a ha‖ ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) := by
  refine opNorm_le_bound _ (by positivity) fun ψ => ?_
  set φ : L2 (Rn n) := weylOp1 n a ha ψ
  have hsq : ‖φ‖ ^ 2 ≤
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖ψ‖) * ‖φ‖ := by
    have hinner : ‖φ‖ ^ 2 = ‖⟪φ, weylOp1 n a ha ψ⟫_ℂ‖ := by
      have h1 : ⟪φ, weylOp1 n a ha ψ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [show weylOp1 n a ha ψ = φ from rfl, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hinner, inner_weylOp1_eq_integral_wigner]
    have hm := wignerTransform_moyal ψ φ ψ φ
    rw [finrank_euclideanSpace_fin, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hm
    have hwn_int : Integrable (fun z => ‖wignerTransform ψ φ z‖ ^ 2) volume :=
      (hm.1.norm).congr (Eventually.of_forall fun z => by
        dsimp only; rw [norm_mul, norm_star, sq])
    have hwn_val : ∫ z, ‖wignerTransform ψ φ z‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ n * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
      have hre := congrArg Complex.re hm.2
      have hL : (∫ z, star (wignerTransform ψ φ z) * wignerTransform ψ φ z).re =
          ∫ z, ‖wignerTransform ψ φ z‖ ^ 2 := by
        have h1 : (fun z => star (wignerTransform ψ φ z) * wignerTransform ψ φ z) =
            fun z => ((‖wignerTransform ψ φ z‖ ^ 2 : ℝ) : ℂ) := by
          ext z; rw [Complex.star_def, Complex.conj_mul']; norm_cast
        rw [h1, integral_complex_ofReal, Complex.ofReal_re]
      rw [hL] at hre
      have hR : ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ((‖ψ‖ : ℂ) ^ 2) *
          ((‖φ‖ : ℂ) ^ 2)).re = (2 * Real.pi)⁻¹ ^ n * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
        have : ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ((‖ψ‖ : ℂ) ^ 2) * ((‖φ‖ : ℂ) ^ 2)) =
            (((2 * Real.pi)⁻¹ ^ n * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre]; convert hR using 2
    have hcs : ∫ z, ‖a z‖ * ‖wignerTransform ψ φ z‖ ≤
        (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ z, ‖wignerTransform ψ φ z‖ ^ 2) ^ (1 / 2 : ℝ) := by
      have h1 : MemLp (fun z => ‖a z‖) 2 volume :=
        (memLp_two_iff_integrable_sq_norm ha.norm.aestronglyMeasurable).mpr
          (by simpa using ha2)
      have h2 : MemLp (fun z => ‖wignerTransform ψ φ z‖) 2 volume :=
        (memLp_two_iff_integrable_sq_norm
          (continuous_wignerTransform ψ φ).norm.aestronglyMeasurable).mpr
          (by simpa using hwn_int)
      have hhi := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
        (f := fun z => ‖a z‖) (g := fun z => ‖wignerTransform ψ φ z‖)
        (by simpa using h1) (by simpa using h2)
      have hL : ∫ z, ‖a z‖ * ‖wignerTransform ψ φ z‖ ≤
          ∫ z, ‖‖a z‖ * ‖wignerTransform ψ φ z‖‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          (h1.integrable_mul h2).norm (Eventually.of_forall fun z => le_abs_self _)
      exact hL.trans (by simpa [norm_mul, one_div] using hhi)
    have hwn_sqrt : (∫ z, ‖wignerTransform ψ φ z‖ ^ 2) ^ (1 / 2 : ℝ) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ψ‖ * ‖φ‖ := by
      rw [hwn_val, Real.mul_rpow (by positivity) (sq_nonneg _),
        Real.mul_rpow (by positivity) (sq_nonneg _),
        show (‖ψ‖ ^ 2) ^ (1 / 2 : ℝ) = ‖ψ‖ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num,
        show (‖φ‖ ^ 2) ^ (1 / 2 : ℝ) = ‖φ‖ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num,
        show ((2 * Real.pi)⁻¹ ^ n) ^ (1 / 2 : ℝ) = (2 * Real.pi) ^ (-(n : ℝ) / 2) by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
            ← Real.rpow_mul (by positivity)]
          congr 1; ring]
    calc ‖∫ z, a z * wignerTransform ψ φ z‖
        ≤ ∫ z, ‖a z * wignerTransform ψ φ z‖ := norm_integral_le_integral_norm _
      _ = ∫ z, ‖a z‖ * ‖wignerTransform ψ φ z‖ := by congr 1 with z; rw [norm_mul]
      _ ≤ (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ z, ‖wignerTransform ψ φ z‖ ^ 2) ^ (1 / 2 : ℝ) := hcs
      _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖ψ‖ * ‖φ‖ := by
          rw [hwn_sqrt]; ring
  by_cases hφ : ‖φ‖ = 0
  · rw [hφ]; positivity
  · nlinarith [lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ)]

/-- Semiclassical Weyl quantization `Op_ℏ^w(a)` for `ℏ > 0` and `a ∈ L¹(ℝ^{2n})`, defined by
unitary conjugation of `Op_1^w(z ↦ a(√ℏ z))` by `semiclassicalScale n h hh`. -/
def weylOpH (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let U := semiclassicalScale n h hh
  let ha' : Integrable (fun z => a (Real.sqrt h • z)) volume :=
    ha.comp_smul (Real.sqrt_pos.mpr hh).ne'
  U.toLinearIsometry.toContinuousLinearMap ∘L weylOp1 n (fun z => a (Real.sqrt h • z)) ha' ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

theorem inner_weylOpH_eq_integral_wignerH (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (ψ φ : L2 (Rn n)) :
    ⟪φ, weylOpH n h hh a ha ψ⟫_ℂ = ∫ z, a z * wignerH n h hh ψ φ z := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let U := semiclassicalScale n h hh
  have h1 : ⟪φ, weylOpH n h hh a ha ψ⟫_ℂ =
      ⟪U.symm φ, weylOp1 n (fun z => a (Real.sqrt h • z)) (ha.comp_smul hsh.ne')
        (U.symm ψ)⟫_ℂ := by
    change ⟪φ, U (weylOp1 n (fun z => a (Real.sqrt h • z)) (ha.comp_smul hsh.ne')
      (U.symm ψ))⟫_ℂ = _
    rw [← U.symm.inner_map_map φ, U.symm_apply_apply]
  rw [h1, inner_weylOp1_eq_integral_wigner]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun z : Rn n × Rn n => a z * wignerH n h hh ψ φ z) (Real.sqrt h) (hR := hsh.le)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  have hjac : (Real.sqrt h ^ Module.finrank ℝ (Rn n × Rn n))⁻¹ = h⁻¹ ^ n := by
    rw [hfr, pow_mul, Real.sq_sqrt hh.le, inv_pow]
  rw [hjac] at hsc
  rw [show ∫ z, a (Real.sqrt h • z) * wignerTransform (U.symm ψ) (U.symm φ) z =
      ∫ z, ((h ^ n : ℝ) : ℂ) * (a (Real.sqrt h • z) * wignerH n h hh ψ φ (Real.sqrt h • z)) by
    congr 1 with z; unfold wignerH
    rw [inv_smul_smul₀ hsh.ne', ← mul_assoc, mul_comm ((h ^ n : ℝ) : ℂ) (a _), mul_assoc,
      ← mul_assoc ((h ^ n : ℝ) : ℂ), show ((h ^ n : ℝ) : ℂ) * ((h⁻¹ ^ n : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hh.ne',
          one_pow, Complex.ofReal_one], one_mul]]
  have hmul : ∫ z, ((h ^ n : ℝ) : ℂ) *
        (a (Real.sqrt h • z) * wignerH n h hh ψ φ (Real.sqrt h • z)) =
      ((h ^ n : ℝ) : ℂ) * ∫ z, a (Real.sqrt h • z) * wignerH n h hh ψ φ (Real.sqrt h • z) :=
    integral_const_mul _ _
  rw [hmul, hsc, Complex.real_smul, ← mul_assoc,
    show ((h ^ n : ℝ) : ℂ) * ((h⁻¹ ^ n : ℝ) : ℂ) = 1 by
      rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ hh.ne',
        one_pow, Complex.ofReal_one], one_mul]

theorem weylOpH_adjoint (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    (weylOpH n h hh a ha).adjoint = weylOpH n h hh (star ∘ a) (integrable_star_comp ha) := by
  symm
  refine (eq_adjoint_iff _ _).mpr fun φ ψ => ?_
  have hL : ⟪weylOpH n h hh (star ∘ a) (integrable_star_comp ha) φ, ψ⟫_ℂ =
      starRingEnd ℂ ⟪ψ, weylOpH n h hh (star ∘ a) (integrable_star_comp ha) φ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hL, inner_weylOpH_eq_integral_wignerH, inner_weylOpH_eq_integral_wignerH, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [Function.comp_apply]
  rw [← Complex.star_def, star_mul, star_star, wignerH_star, mul_comm]

theorem norm_weylOpH_le_L1 (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    ‖weylOpH n h hh a ha‖ ≤ (Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  refine opNorm_le_bound _ (by positivity) fun ψ => ?_
  change ‖semiclassicalScale n h hh (weylOp1 n (fun z => a (Real.sqrt h • z))
    (ha.comp_smul hsh.ne') ((semiclassicalScale n h hh).symm ψ))‖ ≤ _
  rw [(semiclassicalScale n h hh).norm_map]
  calc _ ≤ (Real.pi⁻¹ ^ n * ∫ z, ‖a (Real.sqrt h • z)‖) *
          ‖(semiclassicalScale n h hh).symm ψ‖ :=
        (le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_weylOp1_le_L1 n _ (ha.comp_smul hsh.ne'))
            (norm_nonneg _))
    _ = (Real.pi * h)⁻¹ ^ n * (∫ z, ‖a z‖) * ‖ψ‖ := by
        rw [(semiclassicalScale n h hh).symm.norm_map]
        have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
          (fun z => ‖a z‖) (Real.sqrt h) (hR := hsh.le)
        have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
          rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
        rw [hsc, hfr, pow_mul, Real.sq_sqrt hh.le, smul_eq_mul, ← mul_assoc]
        congr 1
        rw [mul_inv, mul_pow, inv_pow, inv_pow]

theorem norm_weylOpH_le_L2 (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume)
    (ha2 : Integrable (fun z => ‖a z‖ ^ 2) volume) :
    ‖weylOpH n h hh a ha‖ ≤
      (2 * Real.pi * h) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  refine opNorm_le_bound _ (by positivity) fun ψ => ?_
  change ‖semiclassicalScale n h hh (weylOp1 n (fun z => a (Real.sqrt h • z))
    (ha.comp_smul hsh.ne') ((semiclassicalScale n h hh).symm ψ))‖ ≤ _
  rw [(semiclassicalScale n h hh).norm_map]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun z => ‖a z‖ ^ 2) (Real.sqrt h) (hR := hsh.le)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  rw [hfr, pow_mul, Real.sq_sqrt hh.le, smul_eq_mul] at hsc
  have hbd := norm_weylOp1_le_L2 n (fun z => a (Real.sqrt h • z)) (ha.comp_smul hsh.ne')
    (ha2.comp_smul hsh.ne')
  calc _ ≤ ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∫ z, ‖a (Real.sqrt h • z)‖ ^ 2) ^ (1 / 2 : ℝ)) *
          ‖(semiclassicalScale n h hh).symm ψ‖ :=
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    _ = (2 * Real.pi * h) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ) * ‖ψ‖ := by
        rw [(semiclassicalScale n h hh).symm.norm_map, hsc,
          Real.mul_rpow (by positivity) (integral_nonneg fun _ => sq_nonneg _)]
        have hfac : (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (((Real.sqrt h ^ (2 * n))⁻¹) ^ (1 / 2 : ℝ)) =
            (2 * Real.pi * h) ^ (-(n : ℝ) / 2) := by
          rw [pow_mul, Real.sq_sqrt hh.le, ← Real.rpow_natCast, ← Real.rpow_neg hh.le,
            ← Real.rpow_mul hh.le, show -(n : ℝ) * (1 / 2 : ℝ) = -(n : ℝ) / 2 by ring,
            ← Real.mul_rpow (by positivity) hh.le]
        rw [show (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            ((h ^ n)⁻¹ ^ (1 / 2 : ℝ) * (∫ x, ‖a x‖ ^ 2) ^ (1 / 2 : ℝ)) =
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((h ^ n)⁻¹ ^ (1 / 2 : ℝ))) *
              (∫ x, ‖a x‖ ^ 2) ^ (1 / 2 : ℝ) by ring,
          show (h ^ n)⁻¹ = (Real.sqrt h ^ (2 * n))⁻¹ by rw [pow_mul, Real.sq_sqrt hh.le], hfac]

/-! ### Exact metaplectic covariance of Weyl quantization -/

theorem sympAction_det_eq_one {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    LinearMap.det (sympAction S).toLinearMap = 1 := by
  let e : (Rn n × Rn n) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    { toFun := phaseToSum n
      invFun := sumToPhase n
      map_add' := fun z₁ z₂ => by ext (j | j) <;> rfl
      map_smul' := fun r z => by ext (j | j) <;> rfl
      left_inv := sumToPhase_phaseToSum n
      right_inv := phaseToSum_sumToPhase n }
  have hconj : (sympAction S).toLinearMap =
      e.symm.conj (Matrix.toLin' (S : Matrix _ _ ℝ)) := by
    apply LinearMap.ext; intro z; rfl
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj (Matrix.toLin' (S : Matrix _ _ ℝ)) e.symm, LinearMap.det_toLin']
  exact SymplecticGroup.det_eq_one S.2

/-- Exact **metaplectic covariance** of Weyl quantization for all `M ∈ Mpᶜ(2n)`:
`U_M Op_1^w(a) U_M^* = Op_1^w(a ∘ S_M^{-1})`. -/
theorem weylOp1_metaplectic (n : ℕ) (M : MetaplecticExtended n)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume)
    (ha' : Integrable (fun z => a (sympAction M.symp⁻¹ z)) volume) :
    M.op.toLinearIsometry.toContinuousLinearMap ∘L weylOp1 n a ha ∘L
        M.op.symm.toLinearIsometry.toContinuousLinearMap =
      weylOp1 n (fun z => a (sympAction M.symp⁻¹ z)) ha' := by
  ext ψ : 1
  refine ext_inner_left ℂ fun φ => ?_
  change ⟪φ, M.op (weylOp1 n a ha (M.op.symm ψ))⟫_ℂ = ⟪φ, weylOp1 n _ ha' ψ⟫_ℂ
  rw [← M.op.symm.inner_map_map φ, M.op.symm_apply_apply,
    inner_weylOp1_eq_integral_wigner, inner_weylOp1_eq_integral_wigner]
  let Sinv : (Rn n × Rn n) ≃ₗ[ℝ] (Rn n × Rn n) := sympAction M.symp⁻¹
  have hdet : LinearMap.det Sinv.toLinearMap = 1 := sympAction_det_eq_one M.symp⁻¹
  have hmp : MeasurePreserving Sinv volume volume :=
    ⟨Sinv.toContinuousLinearEquiv.continuous.measurable, by
      have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (Rn n × Rn n)) (f := Sinv.toLinearMap) (by rw [hdet]; exact one_ne_zero)
      rw [hdet] at hm
      exact hm.trans (by simp)⟩
  have heq : (fun z => a (Sinv z) * wignerTransform ψ φ z) =
      fun z => a (Sinv z) *
        wignerTransform (M.op.symm ψ) (M.op.symm φ) (Sinv z) := by
    ext z; congr 1
    have hw := wignerTransform_metaplectic M (M.op.symm ψ) (M.op.symm φ) z
    rw [M.op.apply_symm_apply, M.op.apply_symm_apply] at hw
    exact hw
  rw [heq]
  exact (hmp.integral_comp Sinv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun w => a w * wignerTransform (M.op.symm ψ) (M.op.symm φ) w)).symm

end WeylBochner

/-! ### Symplectic Fourier transform & representation -/

section SympFourier

/-- Symplectic Fourier transform on phase space `ℝⁿ × ℝⁿ`:
`ℱ_σ a(w) = ∫_{ℝ^{2n}} a(z) e^{-i σ(z, w)} dz`. -/
def sympFourier (n : ℕ) (a : Rn n × Rn n → ℂ) (w : Rn n × Rn n) : ℂ :=
  ∫ z : Rn n × Rn n, a z * Complex.exp (-Complex.I * (sympForm z w : ℂ))

/-- Symplectic Fourier transform written via the standard complex structure `sympJ`. -/
theorem sympFourier_eq_physFourier (n : ℕ) (a : Rn n × Rn n → ℂ) (w : Rn n × Rn n) :
    sympFourier n a w =
      ∫ z : Rn n × Rn n, a z *
        Complex.exp (-Complex.I *
          ((⟪(sympJ (Rn n) z).1, w.1⟫_ℝ + ⟪(sympJ (Rn n) z).2, w.2⟫_ℝ : ℝ) : ℂ)) := by
  unfold sympFourier
  congr 1 with z
  rw [sympForm_eq_inner_sympJ]

/-- Parity fixes the Gaussian ground state `g₀`. -/
theorem parityL2_gaussGround (n : ℕ) :
    parityL2 (Rn n) (gaussGround (Rn n)) = gaussGround (Rn n) := by
  apply L2_ext_ae
  have hmp : MeasurePreserving (fun x : Rn n => -x) volume volume :=
    Measure.measurePreserving_neg volume
  filter_upwards [parityL2_coeFn (gaussGround (Rn n)),
    hmp.quasiMeasurePreserving.ae_eq_comp (gaussGround_coeFn (V := Rn n)),
    gaussGround_coeFn (V := Rn n)] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  simp [gaussGroundFun]

/-- Explicit Gaussian formula for the cross-Wigner transform of two coherent states. -/
theorem wignerTransform_coherent (n : ℕ) (b₁ b₂ z : Rn n × Rn n) :
    wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n))) z =
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        Complex.exp (Complex.I / 2 * (sympForm b₁ b₂ : ℂ) +
          Complex.I * (sympForm z (b₁ - b₂) : ℂ)) *
        Complex.exp (-((‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
          ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 : ℝ) : ℂ)) := by
  rw [wignerTransform_eq_parity_inner, finrank_euclideanSpace_fin, schrodingerWeyl_op]
  have hp := parityL2_intertwine_weyl b₂ (gaussGround (Rn n))
  rw [schrodingerWeyl_op, schrodingerWeyl_op, parityL2_gaussGround] at hp
  rw [hp]
  have hadj : ⟪schrodingerOp ((2 : ℝ) • z) (schrodingerOp (-b₂) (gaussGround (Rn n))),
      schrodingerOp b₁ (gaussGround (Rn n))⟫_ℂ =
      ⟪schrodingerOp (-b₁) (schrodingerOp ((2 : ℝ) • z)
        (schrodingerOp (-b₂) (gaussGround (Rn n)))), gaussGround (Rn n)⟫_ℂ := by
    rw [← adjoint_inner_left (schrodingerOp b₁), schrodingerOp_adjoint]
  rw [hadj]
  have hc1 : schrodingerOp ((2 : ℝ) • z) (schrodingerOp (-b₂) (gaussGround (Rn n))) =
      Complex.exp (-(Complex.I / 2) * (sympForm ((2 : ℝ) • z) (-b₂) : ℂ)) •
        schrodingerOp ((2 : ℝ) • z - b₂) (gaussGround (Rn n)) := by
    have h := congrFun (congrArg DFunLike.coe (schrodingerOp_ccr ((2 : ℝ) • z) (-b₂)))
      (gaussGround (Rn n))
    simpa [sub_eq_add_neg] using h
  rw [hc1, map_smul, inner_smul_left]
  have hc2 : schrodingerOp (-b₁) (schrodingerOp ((2 : ℝ) • z - b₂) (gaussGround (Rn n))) =
      Complex.exp (-(Complex.I / 2) * (sympForm (-b₁) ((2 : ℝ) • z - b₂) : ℂ)) •
        schrodingerOp ((2 : ℝ) • z - b₁ - b₂) (gaussGround (Rn n)) := by
    have h := congrFun (congrArg DFunLike.coe (schrodingerOp_ccr (-b₁) ((2 : ℝ) • z - b₂)))
      (gaussGround (Rn n))
    simpa [show -b₁ + ((2 : ℝ) • z - b₂) = (2 : ℝ) • z - b₁ - b₂ by abel] using h
  rw [hc2, inner_smul_left, ← inner_conj_symm _ (gaussGround (Rn n))]
  have hgg := inner_gaussGround_schrodingerOp (V := Rn n) ((2 : ℝ) • z - b₁ - b₂)
  rw [schrodingerWeyl_op] at hgg
  rw [hgg]
  simp only [mul_assoc]
  congr 1
  rw [show starRingEnd ℂ (Complex.exp (-((‖((2 : ℝ) • z - b₁ - b₂).1‖ ^ 2 +
      ‖((2 : ℝ) • z - b₁ - b₂).2‖ ^ 2 : ℝ) : ℂ) / 4)) =
      Complex.exp (-((‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
        ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 : ℝ) : ℂ)) by
    rw [← Complex.exp_conj]
    have hreal : (-((‖((2 : ℝ) • z - b₁ - b₂).1‖ ^ 2 +
        ‖((2 : ℝ) • z - b₁ - b₂).2‖ ^ 2 : ℝ) : ℂ) / 4) =
        ((-(‖((2 : ℝ) • z - b₁ - b₂).1‖ ^ 2 +
          ‖((2 : ℝ) • z - b₁ - b₂).2‖ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.conj_ofReal]; congr 1
    have hsq : ∀ (u v w : Rn n),
        ‖(2 : ℝ) • u - v - w‖ ^ 2 / 4 = ‖u - (1 / 2 : ℝ) • (v + w)‖ ^ 2 := fun u v w => by
      have heq : (2 : ℝ) • u - v - w = (2 : ℝ) • (u - (1 / 2 : ℝ) • (v + w)) := by
        rw [smul_sub, smul_smul]; norm_num; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
    have h1 := hsq z.1 b₁.1 b₂.1
    have h2 := hsq z.2 b₁.2 b₂.2
    push_cast
    have hreal_eq : -(‖(2 : ℝ) • z.1 - b₁.1 - b₂.1‖ ^ 2 + ‖(2 : ℝ) • z.2 - b₁.2 - b₂.2‖ ^ 2) / 4 =
        -(‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 + ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2) := by
      linarith
    have hc_eq : ((-(‖(2 : ℝ) • z.1 - b₁.1 - b₂.1‖ ^ 2 +
        ‖(2 : ℝ) • z.2 - b₁.2 - b₂.2‖ ^ 2) / 4 : ℝ) : ℂ) =
        ((-(‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
          ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2) : ℝ) : ℂ) :=
      congrArg ((↑) : ℝ → ℂ) hreal_eq
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_pow] using hc_eq]
  rw [← mul_assoc, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  have hsf1 : sympForm ((2 : ℝ) • z) (-b₂) = -2 * sympForm z b₂ := by
    rw [sympForm_smul_left, sympForm_neg_right]; ring
  have hsf2 : sympForm (-b₁) ((2 : ℝ) • z - b₂) = 2 * sympForm z b₁ + sympForm b₁ b₂ := by
    rw [sympForm_neg_left, sympForm_sub_right, sympForm_smul_right,
      sympForm_skew b₁ z]; ring
  have hsf3 : sympForm z (b₁ - b₂) = sympForm z b₁ - sympForm z b₂ := sympForm_sub_right z b₁ b₂
  rw [hsf1, hsf2, hsf3]
  simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Integrability of the cross-Wigner transform of any two coherent states. -/
theorem wignerTransform_coherent_integrable (n : ℕ) (b₁ b₂ : Rn n × Rn n) :
    Integrable (wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
      (schrodingerOp b₂ (gaussGround (Rn n)))) volume := by
  have hg : ∀ c : Rn n, Integrable (fun x : Rn n => Real.exp (-‖x - c‖ ^ 2)) volume := fun c => by
    have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (1 : ℂ)) one_pos 0 (0 : Rn n)).norm
    have h1 : Integrable (fun x : Rn n => Real.exp (-‖x‖ ^ 2)) volume :=
      h0.congr (Eventually.of_forall fun x => by
        dsimp only
        rw [Complex.norm_exp]; congr 1
        have : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ)) =
            ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re])
    exact h1.comp_sub_right c
  have hprod := (hg ((1 / 2 : ℝ) • (b₁.1 + b₂.1))).mul_prod (hg ((1 / 2 : ℝ) • (b₁.2 + b₂.2)))
  refine (hprod.const_mul (Real.pi⁻¹ ^ n)).mono'
    (continuous_wignerTransform _ _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [wignerTransform_coherent, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, Complex.norm_exp]
  have hph : (Complex.I / 2 * (sympForm b₁ b₂ : ℂ) +
      Complex.I * (sympForm z (b₁ - b₂) : ℂ)).re = 0 := by
    have : Complex.I / 2 * (sympForm b₁ b₂ : ℂ) + Complex.I * (sympForm z (b₁ - b₂) : ℂ) =
        ((sympForm b₁ b₂ / 2 + sympForm z (b₁ - b₂) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  have hre : (-((‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
      ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 : ℝ) : ℂ)).re =
      -‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
        -‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 := by
    rw [show -((‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
        ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 : ℝ) : ℂ) =
        ((-‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
          -‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hph, Real.exp_zero, mul_one, hre, Real.exp_add]

/-- Explicit Gaussian formula for the Weyl matrix element between two coherent states. -/
theorem inner_coherent_schrodingerOp (n : ℕ) (b₁ b₂ w : Rn n × Rn n) :
    ⟪schrodingerOp b₂ (gaussGround (Rn n)),
      schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      Complex.exp (Complex.I / 2 * (sympForm (b₁ + b₂) w : ℂ) -
        Complex.I / 2 * (sympForm b₁ b₂ : ℂ)) *
        Complex.exp (-((‖w.1 + b₁.1 - b₂.1‖ ^ 2 +
          ‖w.2 + b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4) := by
  have hadj : ⟪schrodingerOp b₂ (gaussGround (Rn n)),
      schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      ⟪gaussGround (Rn n), schrodingerOp (-b₂)
        (schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n))))⟫_ℂ := by
    rw [← adjoint_inner_right (schrodingerOp b₂), schrodingerOp_adjoint]
  rw [hadj]
  have hc1 : schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n))) =
      Complex.exp (-(Complex.I / 2) * (sympForm w b₁ : ℂ)) •
        schrodingerOp (w + b₁) (gaussGround (Rn n)) :=
    congrFun (congrArg DFunLike.coe (schrodingerOp_ccr w b₁)) (gaussGround (Rn n))
  rw [hc1, map_smul, inner_smul_right]
  have hc2 : schrodingerOp (-b₂) (schrodingerOp (w + b₁) (gaussGround (Rn n))) =
      Complex.exp (-(Complex.I / 2) * (sympForm (-b₂) (w + b₁) : ℂ)) •
        schrodingerOp (w + b₁ - b₂) (gaussGround (Rn n)) := by
    have h := congrFun (congrArg DFunLike.coe (schrodingerOp_ccr (-b₂) (w + b₁)))
      (gaussGround (Rn n))
    simpa [show -b₂ + (w + b₁) = w + b₁ - b₂ by abel] using h
  rw [hc2, inner_smul_right]
  have hgg := inner_gaussGround_schrodingerOp (V := Rn n) (w + b₁ - b₂)
  rw [schrodingerWeyl_op] at hgg
  rw [hgg, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [sympForm_neg_left, sympForm_add_right, sympForm_add_left,
    sympForm_skew w b₁, sympForm_skew b₂ b₁]
  push_cast; ring

/-- Integrability of the Weyl matrix element `w ↦ ⟪W(b₂) g₀, W(w) W(b₁) g₀⟫`. -/
theorem integrable_inner_coherent_schrodingerOp (n : ℕ) (b₁ b₂ : Rn n × Rn n) :
    Integrable (fun w : Rn n × Rn n =>
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) volume := by
  have hg : ∀ c : Rn n, Integrable (fun x : Rn n => Real.exp (-(‖x + c‖ ^ 2) / 4)) volume :=
    fun c => by
      have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Rn n) (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : Rn n)).norm
      have h1 : Integrable (fun x : Rn n => Real.exp (-(‖x‖ ^ 2) / 4)) volume :=
        h0.congr (Eventually.of_forall fun x => by
          dsimp only
          rw [Complex.norm_exp]; congr 1
          have : (-(1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ)) =
              ((-(‖x‖ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re])
      exact h1.comp_add_right c
  have hprod := (hg (b₁.1 - b₂.1)).mul_prod (hg (b₁.2 - b₂.2))
  refine hprod.mono'
    ((continuous_const.inner (schrodingerOp_strongCont _)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [inner_coherent_schrodingerOp, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hph : (Complex.I / 2 * (sympForm (b₁ + b₂) w : ℂ) -
      Complex.I / 2 * (sympForm b₁ b₂ : ℂ)).re = 0 := by
    rw [show Complex.I / 2 * (sympForm (b₁ + b₂) w : ℂ) - Complex.I / 2 * (sympForm b₁ b₂ : ℂ) =
      (((sympForm (b₁ + b₂) w - sympForm b₁ b₂) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hre : (-((‖w.1 + b₁.1 - b₂.1‖ ^ 2 +
      ‖w.2 + b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4).re =
      -(‖w.1 + (b₁.1 - b₂.1)‖ ^ 2) / 4 + -(‖w.2 + (b₁.2 - b₂.2)‖ ^ 2) / 4 := by
    have : (-((‖w.1 + b₁.1 - b₂.1‖ ^ 2 +
        ‖w.2 + b₁.2 - b₂.2‖ ^ 2 : ℝ) : ℂ) / 4) =
        ((-(‖w.1 + (b₁.1 - b₂.1)‖ ^ 2) / 4 +
          -(‖w.2 + (b₁.2 - b₂.2)‖ ^ 2) / 4 : ℝ) : ℂ) := by
      simp only [add_sub_assoc]; push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hph, Real.exp_zero, one_mul, hre, Real.exp_add]

/-- Gaussian Fourier identity on `ℝⁿ`:
`∫ v, exp(-‖v‖² / 4 + i ⟪a, v⟫) = (4π)^{n/2} exp(-‖a‖²)`. -/
private lemma integral_cexp_neg_quarter_sq_add_I_inner {n : ℕ} (a : Rn n) :
    ∫ v : Rn n, Complex.exp (-((1 / 4 : ℂ) * (‖v‖ ^ 2 : ℂ)) + Complex.I * (⟪a, v⟫_ℝ : ℂ)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * Complex.exp (-(‖a‖ ^ 2 : ℂ)) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
    (fun v : Rn n =>
      Complex.exp (-((1 / 4 : ℂ) * (‖v‖ ^ 2 : ℂ)) + Complex.I * (⟪a, v⟫_ℝ : ℂ)))
  simp only [MeasurableEquiv.coe_toLp] at hmp
  rw [← hmp]
  have hconv : (fun x : Fin n → ℝ =>
      Complex.exp (-((1 / 4 : ℂ) * (‖WithLp.toLp 2 x‖ ^ 2 : ℂ)) +
        Complex.I * (⟪a, WithLp.toLp 2 x⟫_ℝ : ℂ))) =
      fun x : Fin n → ℝ =>
        Complex.exp (-(1 / 4 : ℂ) * ∑ j : Fin n, (x j : ℂ) ^ 2 +
          ∑ j : Fin n, (Complex.I * (a.ofLp j : ℂ)) * (x j : ℂ)) := by
    ext x; congr 1
    have hn : (‖WithLp.toLp 2 x‖ ^ 2 : ℂ) = ∑ j : Fin n, (x j : ℂ) ^ 2 := by
      exact_mod_cast (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)).trans
        (by simp [Real.norm_eq_abs, sq_abs])
    have hi : (⟪a, WithLp.toLp 2 x⟫_ℝ : ℂ) = ∑ j : Fin n, (a.ofLp j : ℂ) * (x j : ℂ) := by
      rw [PiLp.inner_apply]; push_cast
      exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [hn, hi, neg_mul_eq_neg_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hconv, GaussianFourier.integral_cexp_neg_mul_sum_add (b := (1 / 4 : ℂ)) (by norm_num)]
  rw [Fintype.card_fin]
  have h1 : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have h2 : (∑ j : Fin n, (Complex.I * (a.ofLp j : ℂ)) ^ 2) / (4 * (1 / 4 : ℂ)) =
      -(‖a‖ ^ 2 : ℂ) := by
    have hn : (‖a‖ ^ 2 : ℂ) = ∑ j : Fin n, (a.ofLp j : ℂ) ^ 2 := by
      exact_mod_cast (EuclideanSpace.norm_sq_eq a).trans (by simp [Real.norm_eq_abs, sq_abs])
    rw [show (4 * (1 / 4 : ℂ)) = 1 by ring, div_one, hn, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Complex.I_sq]; ring
  rw [h1, h2]

/-- Exact symplectic Fourier recovery of the coherent-state cross-Wigner function. -/
theorem sympFourier_inner_coherent_eq_wigner (n : ℕ) (b₁ b₂ z : Rn n × Rn n) :
    (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
      ∫ w : Rn n × Rn n, Complex.exp (-Complex.I * (sympForm z w : ℂ)) *
        ⟪schrodingerOp b₂ (gaussGround (Rn n)),
          schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      wignerTransform (schrodingerOp b₁ (gaussGround (Rn n)))
        (schrodingerOp b₂ (gaussGround (Rn n))) z := by
  have htr := integral_sub_right_eq_self (μ := (volume : Measure (Rn n × Rn n)))
    (fun w : Rn n × Rn n => Complex.exp (-Complex.I * (sympForm z w : ℂ)) *
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) (b₁ - b₂)
  rw [← htr]
  set c : Rn n × Rn n := (1 / 2 : ℝ) • (b₁ + b₂) - z
  have hphase_eq : ∀ u : Rn n × Rn n,
      Complex.exp (-Complex.I * (sympForm z (u - (b₁ - b₂)) : ℂ)) *
        ⟪schrodingerOp b₂ (gaussGround (Rn n)),
          schrodingerOp (u - (b₁ - b₂)) (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      Complex.exp (Complex.I / 2 * (sympForm b₁ b₂ : ℂ) +
        Complex.I * (sympForm z (b₁ - b₂) : ℂ)) *
      (Complex.exp (-((1 / 4 : ℂ) * (‖u.1‖ ^ 2 : ℂ)) + Complex.I * (⟪-c.2, u.1⟫_ℝ : ℂ)) *
       Complex.exp (-((1 / 4 : ℂ) * (‖u.2‖ ^ 2 : ℂ)) + Complex.I * (⟪c.1, u.2⟫_ℝ : ℂ))) := by
    intro u
    rw [inner_coherent_schrodingerOp, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    have hnorm1 : (u - (b₁ - b₂)).1 + b₁.1 - b₂.1 = u.1 := by simp [sub_eq_add_neg]; abel
    have hnorm2 : (u - (b₁ - b₂)).2 + b₁.2 - b₂.2 = u.2 := by simp [sub_eq_add_neg]; abel
    rw [hnorm1, hnorm2]
    have hsf : sympForm (b₁ + b₂) (u - (b₁ - b₂)) =
        sympForm (b₁ + b₂) u + 2 * sympForm b₁ b₂ := by
      rw [sympForm_sub_right, sympForm_add_left b₁ b₂ u,
        sympForm_add_left b₁ b₂ (b₁ - b₂),
        sympForm_sub_right b₁ b₁ b₂, sympForm_sub_right b₂ b₁ b₂,
        sympForm_self, sympForm_self, sympForm_skew b₂ b₁]; ring
    have hsfz : sympForm z (u - (b₁ - b₂)) = sympForm z u - sympForm z (b₁ - b₂) :=
      sympForm_sub_right z u (b₁ - b₂)
    have hlin : sympForm c u = ⟪c.1, u.2⟫_ℝ + ⟪-c.2, u.1⟫_ℝ := by
      unfold sympForm; rw [inner_neg_left]; ring
    have hcu : (1 / 2 : ℝ) * sympForm (b₁ + b₂) u - sympForm z u = sympForm c u := by
      dsimp only [c]
      rw [sympForm_sub_left, sympForm_smul_left]
    rw [hsf, hsfz]
    have hlinC : (Complex.I / 2 * (sympForm (b₁ + b₂) u : ℂ) - Complex.I * (sympForm z u : ℂ)) =
        Complex.I * (⟪-c.2, u.1⟫_ℝ : ℂ) + Complex.I * (⟪c.1, u.2⟫_ℝ : ℂ) := by
      have h1 : (sympForm c u : ℂ) = (⟪-c.2, u.1⟫_ℝ : ℂ) + (⟪c.1, u.2⟫_ℝ : ℂ) := by
        exact_mod_cast (hlin.trans (add_comm _ _))
      have h2 := congrArg ((↑) : ℝ → ℂ) hcu
      push_cast at h2
      linear_combination Complex.I * (h2.trans h1)
    rw [← Complex.exp_add]
    exact congrArg Complex.exp (by push_cast; linear_combination hlinC)
  simp_rw [hphase_eq]
  rw [integral_const_mul]
  change (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
      (Complex.exp _ * ∫ u : Rn n × Rn n,
        Complex.exp (-((1 / 4 : ℂ) * (‖u.1‖ ^ 2 : ℂ)) + Complex.I * (⟪-c.2, u.1⟫_ℝ : ℂ)) *
        Complex.exp (-((1 / 4 : ℂ) * (‖u.2‖ ^ 2 : ℂ)) + Complex.I * (⟪c.1, u.2⟫_ℝ : ℂ))
        ∂(volume.prod volume)) = _
  rw [MeasureTheory.integral_prod_mul
    (f := fun x : Rn n =>
      Complex.exp (-((1 / 4 : ℂ) * (‖x‖ ^ 2 : ℂ)) + Complex.I * (⟪-c.2, x⟫_ℝ : ℂ)))
    (g := fun y : Rn n =>
      Complex.exp (-((1 / 4 : ℂ) * (‖y‖ ^ 2 : ℂ)) + Complex.I * (⟪c.1, y⟫_ℝ : ℂ)))]
  rw [integral_cexp_neg_quarter_sq_add_I_inner (-c.2),
    integral_cexp_neg_quarter_sq_add_I_inner c.1]
  rw [wignerTransform_coherent]
  have hnorm_c : ‖-c.2‖ ^ 2 + ‖c.1‖ ^ 2 =
      ‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 + ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2 := by
    have h1 : ‖c.1‖ = ‖z.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ := by
      change ‖(1 / 2 : ℝ) • (b₁.1 + b₂.1) - z.1‖ = _
      exact norm_sub_rev _ _
    have h2 : ‖-c.2‖ = ‖z.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ := by
      rw [norm_neg]
      change ‖(1 / 2 : ℝ) • (b₁.2 + b₂.2) - z.2‖ = _
      exact norm_sub_rev _ _
    rw [h1, h2, add_comm]
  have hpow : (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
      (((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2)) =
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) := by
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [← Complex.cpow_add _ _ (by exact_mod_cast h4pi),
      show (n : ℂ) / 2 + (n : ℂ) / 2 = (n : ℂ) by ring, Complex.cpow_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    have h2 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    rw [h2, mul_pow, show Real.pi ^ (2 * n) = Real.pi ^ n * Real.pi ^ n by rw [two_mul, pow_add]]
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hpn : Real.pi ^ n ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [h4n, hpn]
  rw [show ((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * Complex.exp (-(‖-c.2‖ ^ 2 : ℂ)) *
        (((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * Complex.exp (-(‖c.1‖ ^ 2 : ℂ))) =
      (((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2) * ((4 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
        Complex.exp (-((‖-c.2‖ ^ 2 + ‖c.1‖ ^ 2 : ℝ) : ℂ)) by
    rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
  rw [hnorm_c, ← mul_assoc, mul_comm (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ), mul_assoc,
    ← mul_assoc (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ), hpow]
  ring

/-- Two bounded operators on `L²(ℝⁿ)` agree whenever all their coherent-state matrix elements
`⟪W(b₂) g₀, T (W(b₁) g₀)⟫` agree. -/
theorem ext_of_inner_coherent {n : ℕ} (A B : L2 (Rn n) →L[ℂ] L2 (Rn n))
    (h : ∀ b₁ b₂ : Rn n × Rn n,
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        A (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        B (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) : A = B := by
  let Sset : Set (L2 (Rn n)) :=
    Set.range fun b : Rn n × Rn n => schrodingerOp b (gaussGround (Rn n))
  have hdense : (Submodule.span ℂ Sset).topologicalClosure = ⊤ := by
    have hd := dense_span_schrodingerWeyl_gaussGround (V := Rn n)
    change (Submodule.span ℂ (Set.range fun b : Rn n × Rn n =>
      (schrodingerWeyl (Rn n)).op b (gaussGround (Rn n)))).topologicalClosure = ⊤ at hd
    simpa [Sset, schrodingerWeyl_op] using hd
  have hker : ∀ u : L2 (Rn n), (∀ b₂ : Rn n × Rn n,
      ⟪schrodingerOp b₂ (gaussGround (Rn n)), (A - B) u⟫_ℂ = 0) → (A - B) u = 0 := by
    intro u hu
    refine ext_inner_left ℂ fun v => ?_
    let Sv : Submodule ℂ (L2 (Rn n)) :=
      (innerSL ℂ ((A - B) u)).toLinearMap.ker
    have hSv_closed : IsClosed (Sv : Set (L2 (Rn n))) :=
      isClosed_eq (innerSL ℂ ((A - B) u)).continuous continuous_const
    have hsub : Submodule.span ℂ Sset ≤ Sv :=
      Submodule.span_le.mpr fun _ ⟨b₂, hb₂⟩ => by
        subst hb₂
        change ⟪(A - B) u, schrodingerOp b₂ (gaussGround (Rn n))⟫_ℂ = 0
        rw [← inner_conj_symm, hu b₂, map_zero]
    have hv : v ∈ Sv :=
      (Submodule.topologicalClosure_minimal (Submodule.span ℂ Sset) hsub hSv_closed)
        (by rw [hdense]; trivial)
    change ⟪(A - B) u, v⟫_ℂ = 0 at hv
    rw [← inner_conj_symm, hv, map_zero]; simp
  have hzero : A - B = 0 := by
    let Su : Submodule ℂ (L2 (Rn n)) := (A - B).toLinearMap.ker
    have hSu_closed : IsClosed (Su : Set (L2 (Rn n))) :=
      isClosed_eq (A - B).continuous continuous_const
    have hsub : Submodule.span ℂ Sset ≤ Su :=
      Submodule.span_le.mpr fun _ ⟨b₁, hb₁⟩ => by
        subst hb₁
        change (A - B) (schrodingerOp b₁ (gaussGround (Rn n))) = 0
        refine hker _ fun b₂ => ?_
        rw [sub_apply, inner_sub_right, h b₁ b₂, sub_self]
    ext u : 1
    have hu : u ∈ Su :=
      (Submodule.topologicalClosure_minimal (Submodule.span ℂ Sset) hsub hSu_closed)
        (by rw [hdense]; trivial)
    exact hu
  exact sub_eq_zero.mp hzero

theorem weylOp1_eq_sympFourier_integral (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : Integrable a volume) (hfa : Integrable (sympFourier n a) volume) (ψ : L2 (Rn n)) :
    weylOp1 n a ha ψ =
      (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
        ∫ w : Rn n × Rn n, sympFourier n a w • schrodingerOp w ψ := by
  have hsf_meas : AEStronglyMeasurable (sympFourier n a) volume := hfa.aestronglyMeasurable
  have hint_rhs : ∀ u : L2 (Rn n),
      Integrable (fun w : Rn n × Rn n => sympFourier n a w • schrodingerOp w u) volume := fun u =>
    (hfa.norm.mul_const ‖u‖).mono'
      (hsf_meas.smul (schrodingerOp_strongCont u).aestronglyMeasurable)
      (Eventually.of_forall fun w => by rw [norm_smul, schrodingerOp_norm])
  let rhsOp : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
    let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
      { toFun := fun u => (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
          ∫ w : Rn n × Rn n, sympFourier n a w • schrodingerOp w u
        map_add' := fun u₁ u₂ => by
          simp_rw [map_add, smul_add]; rw [integral_add (hint_rhs u₁) (hint_rhs u₂), smul_add]
        map_smul' := fun r u => by
          simp only [RingHom.id_apply]
          have : (fun w => sympFourier n a w • schrodingerOp w (r • u)) =
              fun w => r • (sympFourier n a w • schrodingerOp w u) := by
            ext w; rw [map_smul, smul_comm]
          rw [this, integral_smul, smul_comm] }
    L.mkContinuous ((2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w‖) fun u => by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (2 * Real.pi)⁻¹ ^ (2 * n) * ‖∫ w, sympFourier n a w • schrodingerOp w u‖
          ≤ (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w • schrodingerOp w u‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w‖ * ‖u‖ := by
            congr 1; congr 1 with w; rw [norm_smul, schrodingerOp_norm]
        _ = (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ w, ‖sympFourier n a w‖) * ‖u‖ := by
            rw [integral_mul_const, mul_assoc]
  have hcoh : ∀ b₁ b₂ : Rn n × Rn n,
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        weylOp1 n a ha (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
      ⟪schrodingerOp b₂ (gaussGround (Rn n)),
        rhsOp (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ := by
    intro b₁ b₂
    rw [inner_weylOp1_eq_integral_wigner]
    change _ = ⟪schrodingerOp b₂ (gaussGround (Rn n)),
      (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
        ∫ w, sympFourier n a w • schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ
    rw [inner_smul_right,
      show ⟪schrodingerOp b₂ (gaussGround (Rn n)),
          ∫ w, sympFourier n a w • schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
        ∫ w, ⟪schrodingerOp b₂ (gaussGround (Rn n)),
          sympFourier n a w • schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ from
        ((innerSL ℂ _).integral_comp_comm (hint_rhs _)).symm]
    simp_rw [inner_smul_right, sympFourier]
    have hpull : ∀ w : Rn n × Rn n,
        (∫ z, a z * Complex.exp (-Complex.I * (sympForm z w : ℂ))) *
          ⟪schrodingerOp b₂ (gaussGround (Rn n)),
            schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ =
        ∫ z, a z * (Complex.exp (-Complex.I * (sympForm z w : ℂ)) *
          ⟪schrodingerOp b₂ (gaussGround (Rn n)),
            schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) := fun w => by
      rw [← integral_mul_const]; congr 1 with z; ring
    simp_rw [hpull]
    have hprod_int : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        a p.2 * (Complex.exp (-Complex.I * (sympForm p.2 p.1 : ℂ)) *
          ⟪schrodingerOp b₂ (gaussGround (Rn n)),
            schrodingerOp p.1 (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ))
        (volume.prod volume) := by
      have hg := (integrable_inner_coherent_schrodingerOp n b₁ b₂).norm
      have hm_cont : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          Complex.exp (-Complex.I * (sympForm p.2 p.1 : ℂ)) *
            ⟪schrodingerOp b₂ (gaussGround (Rn n)),
              schrodingerOp p.1 (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) := by
        refine (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ?_))).mul
          (continuous_const.inner ((schrodingerOp_strongCont _).comp continuous_fst))
        unfold sympForm
        exact ((continuous_fst.comp continuous_snd).inner (continuous_snd.comp continuous_fst)).sub
          ((continuous_snd.comp continuous_snd).inner (continuous_fst.comp continuous_fst))
      refine (hg.mul_prod ha.norm).mono'
        ((ha.aestronglyMeasurable.comp_snd).mul hm_cont.aestronglyMeasurable)
        (Eventually.of_forall fun p => by
          rw [norm_mul, norm_mul, Complex.norm_exp,
            show (-Complex.I * (sympForm p.2 p.1 : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
            mul_comm])
    rw [integral_integral_swap hprod_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hfact : ∫ w : Rn n × Rn n,
        a z * (Complex.exp (-Complex.I * (sympForm z w : ℂ)) *
          ⟪schrodingerOp b₂ (gaussGround (Rn n)),
            schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ) =
        a z * ∫ w : Rn n × Rn n,
          Complex.exp (-Complex.I * (sympForm z w : ℂ)) *
            ⟪schrodingerOp b₂ (gaussGround (Rn n)),
              schrodingerOp w (schrodingerOp b₁ (gaussGround (Rn n)))⟫_ℂ :=
      integral_const_mul _ _
    dsimp only
    rw [hfact, ← mul_assoc, mul_comm (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ),
      mul_assoc, sympFourier_inner_coherent_eq_wigner]
  exact congrFun (congrArg DFunLike.coe (ext_of_inner_coherent (weylOp1 n a ha) rhsOp hcoh)) ψ

theorem norm_weylOp1_le_sympFourier_L1 (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha : Integrable a volume) (hfa : Integrable (sympFourier n a) volume) :
    ‖weylOp1 n a ha‖ ≤ (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w‖ := by
  refine opNorm_le_bound _ (by positivity) fun ψ => ?_
  rw [weylOp1_eq_sympFourier_integral n a ha hfa ψ, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ ^ (2 * n) * ‖∫ w, sympFourier n a w • schrodingerOp w ψ‖
      ≤ (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w • schrodingerOp w ψ‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w‖ * ‖ψ‖ := by
        congr 1; congr 1 with w; rw [norm_smul, schrodingerOp_norm]
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ w, ‖sympFourier n a w‖) * ‖ψ‖ := by
        rw [integral_mul_const, mul_assoc]

/-- **Theorem 3.1 (`thm:q2-weyl-quantization`)**:
Wigner pairing, adjoint symmetry, `L¹` and `L²` (Hilbert–Schmidt) norm bounds, symplectic Fourier
representation bound, and exact metaplectic covariance for semiclassical Weyl quantization. -/
theorem thm_weyl_quantization (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) :
    (∀ ψ φ : L2 (Rn n), ⟪φ, weylOpH n h hh a ha ψ⟫_ℂ = ∫ z, a z * wignerH n h hh ψ φ z) ∧
    (weylOpH n h hh a ha).adjoint = weylOpH n h hh (star ∘ a) (integrable_star_comp ha) ∧
    ‖weylOpH n h hh a ha‖ ≤ (Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ∧
    (Integrable (fun z => ‖a z‖ ^ 2) volume →
      ‖weylOpH n h hh a ha‖ ≤
        (2 * Real.pi * h) ^ (-(n : ℝ) / 2) * (∫ z, ‖a z‖ ^ 2) ^ (1 / 2 : ℝ)) ∧
    (Integrable (sympFourier n a) volume →
      ‖weylOp1 n a ha‖ ≤ (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖sympFourier n a w‖) ∧
    (∀ (M : MetaplecticExtended n)
        (ha' : Integrable (fun z => a (sympAction M.symp⁻¹ z)) volume),
      M.op.toLinearIsometry.toContinuousLinearMap ∘L weylOp1 n a ha ∘L
          M.op.symm.toLinearIsometry.toContinuousLinearMap =
        weylOp1 n (fun z => a (sympAction M.symp⁻¹ z)) ha') :=
  ⟨fun ψ φ => inner_weylOpH_eq_integral_wignerH n h hh a ha ψ φ,
   weylOpH_adjoint n h hh a ha,
   norm_weylOpH_le_L1 n h hh a ha,
   fun ha2 => norm_weylOpH_le_L2 n h hh a ha ha2,
   fun hfa => norm_weylOp1_le_sympFourier_L1 n a ha hfa,
   fun M ha' => weylOp1_metaplectic n M a ha ha'⟩

end SympFourier

end BotgeQuantum2Lean.Semiclassical
