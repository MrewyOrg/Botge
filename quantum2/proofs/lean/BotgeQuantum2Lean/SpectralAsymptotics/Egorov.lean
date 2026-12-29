/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.HamiltonianFlow
public import BotgeQuantum2Lean.Semiclassical.WeylQuantization
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Metaplectic and Semiclassical `O(ℏ²)` Egorov Theorems

Proves both the exact Egorov theorem for the quantum harmonic oscillator (via metaplectic
Wigner covariance from `Metaplectic.lean`) and the general `O(ℏ²)` semiclassical Egorov
theorem for bounded self-adjoint Weyl-quantized Hamiltonians (via Duhamel differentiation
and the sharp `O(ℏ³)` commutator estimate of `StationaryPhase.lean`):

* `egorov_harmOsc_exact`: exact identity
  `U_osc(-t) Op_1^W(a) U_osc(t) = Op_1^W(a ∘ Φ_t)` for all `a ∈ L¹(ℝ^{2n})` and `t ∈ ℝ`.
* `unitaryExp`: bounded unitary propagator `exp(-i t H)` for any bounded self-adjoint `H`
  on a complex Hilbert space, with group law, unitarity, isometry property, and ODE derivative.
* `semiclassicalProp`: `U_ℏ(t) = exp(-i t Op_ℏ^ℱ(F_H) / ℏ)`.
* `egorov_semiclassical_bound`: sharp `O(ℏ²)` norm bound
  `‖U_ℏ(-t) Op_ℏ^ℱ(F 0) U_ℏ(t) - Op_ℏ^ℱ(F t)‖ ≤ (ℏ² / 24) |t| (2π)^{-4n} C_3`.
* `thm_egorov_theorem`: capstone theorem (`thm:q2-egorov-theorem`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical

namespace BotgeQuantum2Lean.SpectralAsymptotics

/-! ### Exact harmonic-oscillator Egorov theorem -/

private theorem sympAction_harmRot_eq (n : ℕ) (s : ℝ) (z : Rn n × Rn n) :
    sympAction (harmRot n s) z =
      (Real.cos s • z.1 + Real.sin s • z.2, -(Real.sin s • z.1) + Real.cos s • z.2) := by
  apply Prod.ext <;> ext j <;>
    simp [sympAction, harmRot, Matrix.fromBlocks_mulVec, sumToPhase, phaseToSum,
      Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

private theorem measurePreserving_sympAction_harmRot (n : ℕ) (t : ℝ) :
    MeasurePreserving (sympAction (harmRot n t)) volume volume := by
  let e : (Rn n × Rn n) ≃ₗ[ℝ] (Rn n × Rn n) :=
    { toFun := sympAction (harmRot n t)
      invFun := sympAction (harmRot n (-t))
      left_inv := fun z => by
        rw [← sympAction_mul, ← harmRot_add, neg_add_cancel, harmRot_zero, sympAction_one]; rfl
      right_inv := fun z => by
        rw [← sympAction_mul, ← harmRot_add, add_neg_cancel, harmRot_zero, sympAction_one]; rfl
      map_add' := fun z₁ z₂ => by
        rw [sympAction_harmRot_eq, sympAction_harmRot_eq, sympAction_harmRot_eq]
        apply Prod.ext <;> ext j <;> simp <;> ring
      map_smul' := fun r z => by
        rw [sympAction_harmRot_eq, sympAction_harmRot_eq]
        apply Prod.ext <;> ext j <;> simp <;> ring }
  have hnorm : ∀ z : Rn n × Rn n,
      ‖(sympAction (harmRot n t) z).1‖ ^ 2 + ‖(sympAction (harmRot n t) z).2‖ ^ 2 =
        ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z => by
    rw [sympAction_harmRot_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t]
  let eL : WithLp 2 (Rn n × Rn n) ≃ₗᵢ[ℝ] WithLp 2 (Rn n × Rn n) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Rn n × Rn n)).trans
        (e.trans (WithLp.linearEquiv 2 ℝ (Rn n × Rn n)).symm)
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (e x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          exact hnorm x.ofLp
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
          (le_of_sq_le_sq hsq.symm.le (norm_nonneg _)) }
  have hmp_lp : MeasurePreserving eL volume volume := eL.measurePreserving
  have h1 := WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)
  have h2 := h1.symm (MeasurableEquiv.toLp 2 (Rn n × Rn n))
  exact (h2.comp hmp_lp).comp h1

/-- **Exact Egorov theorem for the quantum harmonic oscillator**:
`U_osc(-t) Op_1^W(a) U_osc(t) = Op_1^W(a ∘ Φ_t)` for every `a ∈ L¹(ℝ^{2n})` and `t ∈ ℝ`. -/
theorem egorov_harmOsc_exact (n : ℕ) (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (t : ℝ) :
    (mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap ∘L
      weylOp1 n a ha ∘L
      (mehlerOp n t).toLinearIsometry.toContinuousLinearMap =
    weylOp1 n (fun z => a (hamFlow n (harmOscCl n) t z))
      (by
        have h : (fun z => a (hamFlow n (harmOscCl n) t z)) =
            a ∘ sympAction (harmRot n t) := funext fun z => by
          dsimp only [Function.comp_apply]; rw [hamFlow_harmOsc]
        rw [h]
        exact (measurePreserving_sympAction_harmRot n t).integrable_comp_of_integrable ha) := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  have hL : ⟪φ, ((mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap ∘L
        weylOp1 n a ha ∘L (mehlerOp n t).toLinearIsometry.toContinuousLinearMap) ψ⟫_ℂ =
      ⟪mehlerOp n t φ, weylOp1 n a ha (mehlerOp n t ψ)⟫_ℂ := by
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    have hinv : mehlerOp n (-t) = (mehlerOp n t).symm := by
      apply LinearIsometryEquiv.ext; intro u
      apply (mehlerOp n t).injective
      rw [← mehlerOp_add, add_neg_cancel, mehlerOp_zero, (mehlerOp n t).apply_symm_apply]
    rw [hinv, ← (mehlerOp n t).inner_map_map, (mehlerOp n t).apply_symm_apply]
  rw [hL, inner_weylOp1_eq_integral_wigner, inner_weylOp1_eq_integral_wigner]
  have hcov : ∀ z : Rn n × Rn n,
      wignerTransform (mehlerOp n t ψ) (mehlerOp n t φ) z =
        wignerTransform ψ φ (sympAction (harmRot n (-t)) z) := fun z => by
    have h := wignerTransform_metaplectic (mehlerMetaplectic n t) ψ φ z
    rw [mehlerMetaplectic_op, mehlerMetaplectic_symp, ← harmRot_neg] at h
    exact h
  simp_rw [hcov]
  have hmp := measurePreserving_sympAction_harmRot n t
  have hchg : ∫ z : Rn n × Rn n, a z * wignerTransform ψ φ (sympAction (harmRot n (-t)) z) =
      ∫ w : Rn n × Rn n,
        a (sympAction (harmRot n t) w) * wignerTransform ψ φ w := by
    let eR : (Rn n × Rn n) ≃ᵐ (Rn n × Rn n) :=
      { toFun := sympAction (harmRot n t)
        invFun := sympAction (harmRot n (-t))
        left_inv := fun z => by
          rw [← sympAction_mul, ← harmRot_add, neg_add_cancel, harmRot_zero, sympAction_one]
          exact LinearEquiv.refl_apply _
        right_inv := fun z => by
          rw [← sympAction_mul, ← harmRot_add, add_neg_cancel, harmRot_zero, sympAction_one]
          exact LinearEquiv.refl_apply _
        measurable_toFun := by
          have hc : Continuous (sympAction (harmRot n t)) := by
            have : (⇑(sympAction (harmRot n t)) : Rn n × Rn n → Rn n × Rn n) =
                fun z => (Real.cos t • z.1 + Real.sin t • z.2,
                  -(Real.sin t • z.1) + Real.cos t • z.2) :=
              funext (sympAction_harmRot_eq n t)
            rw [this]; fun_prop
          exact hc.measurable
        measurable_invFun := by
          have hc : Continuous (sympAction (harmRot n (-t))) := by
            have : (⇑(sympAction (harmRot n (-t))) : Rn n × Rn n → Rn n × Rn n) =
                fun z => (Real.cos (-t) • z.1 + Real.sin (-t) • z.2,
                  -(Real.sin (-t) • z.1) + Real.cos (-t) • z.2) :=
              funext (sympAction_harmRot_eq n (-t))
            rw [this]; fun_prop
          exact hc.measurable }
    have hmp_e : MeasurePreserving eR volume volume := hmp
    have := hmp_e.integral_comp'
      (g := fun z : Rn n × Rn n => a z * wignerTransform ψ φ (sympAction (harmRot n (-t)) z))
    refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    change a (sympAction (harmRot n t) w) *
        wignerTransform ψ φ (sympAction (harmRot n (-t)) (sympAction (harmRot n t) w)) = _
    rw [← sympAction_mul, ← harmRot_add, neg_add_cancel, harmRot_zero, sympAction_one]; rfl
  rw [hchg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [hamFlow_harmOsc]

/-! ### Bounded self-adjoint unitary propagator `exp(-i t H)` -/

/-- Bounded unitary propagator `U(t) = exp(-i t H)` on a complex Hilbert space `H`. -/
def unitaryExp {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (H : ℋ →L[ℂ] ℋ) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)

/-- `unitaryExp H 0 = 1`. -/
theorem unitaryExp_zero {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (H : ℋ →L[ℂ] ℋ) : unitaryExp H 0 = 1 := by
  simp [unitaryExp]

/-- One-parameter group law: `unitaryExp H (t₁ + t₂) = unitaryExp H t₁ ∘L unitaryExp H t₂`. -/
theorem unitaryExp_add {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (H : ℋ →L[ℂ] ℋ) (t₁ t₂ : ℝ) :
    unitaryExp H (t₁ + t₂) = unitaryExp H t₁ ∘L unitaryExp H t₂ := by
  let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  unfold unitaryExp
  have hcomm : Commute (-(Complex.I * (t₁ : ℂ)) • H) (-(Complex.I * (t₂ : ℂ)) • H) := by
    rw [Commute, SemiconjBy]; ext x; simp [smul_smul, mul_comm]
  have hadd : -(Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) • H =
      -(Complex.I * (t₁ : ℂ)) • H + -(Complex.I * (t₂ : ℂ)) • H := by
    push_cast; rw [← add_smul]; congr 1; ring
  rw [hadd]
  exact NormedSpace.exp_add_of_commute hcomm

/-- Adjoint of `unitaryExp`: for self-adjoint `H`, `(exp(-i t H))* = exp(i t H)`. -/
theorem unitaryExp_adjoint {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H) (t : ℝ) :
    (unitaryExp H t).adjoint = unitaryExp H (-t) := by
  unfold unitaryExp
  have hsum : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹) • ((-(Complex.I * (t : ℂ)) • H) ^ k))
      (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (-(Complex.I * (t : ℂ)) • H))
  have hsum_adj := hsum.map
    (ContinuousLinearMap.adjoint : (ℋ →L[ℂ] ℋ) ≃ₗᵢ⋆[ℂ] (ℋ →L[ℂ] ℋ)).toAddMonoidHom
    (ContinuousLinearMap.adjoint.continuous)
  have hpow : ∀ k : ℕ, (((-(Complex.I * (t : ℂ)) • H) ^ k).adjoint) =
      (-(Complex.I * ((-t : ℝ) : ℂ)) • H) ^ k := fun k => by
    induction k with
    | zero => simp [ContinuousLinearMap.adjoint_one]
    | succ k ih =>
        rw [pow_succ, pow_succ]
        change (((-(Complex.I * (t : ℂ)) • H) ^ k) ∘L (-(Complex.I * (t : ℂ)) • H)).adjoint = _
        rw [ContinuousLinearMap.adjoint_comp, ih]
        have hstep : (-(Complex.I * (t : ℂ)) • H).adjoint =
            -(Complex.I * ((-t : ℝ) : ℂ)) • H := by
          rw [map_smulₛₗ, hsa]
          congr 1; simp
        rw [hstep]
        have hcomm : Commute (-(Complex.I * ((-t : ℝ) : ℂ)) • H)
            ((-(Complex.I * ((-t : ℝ) : ℂ)) • H) ^ k) :=
          Commute.pow_right rfl k
        exact hcomm.eq
  have hterm : ∀ k : ℕ, ContinuousLinearMap.adjoint
        (((Nat.factorial k : ℂ)⁻¹) • ((-(Complex.I * (t : ℂ)) • H) ^ k)) =
      ((Nat.factorial k : ℂ)⁻¹) • ((-(Complex.I * ((-t : ℝ) : ℂ)) • H) ^ k) := fun k => by
    rw [map_smulₛₗ, hpow k]
    congr 1; simp
  have hsum_rhs : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹) •
        ((-(Complex.I * ((-t : ℝ) : ℂ)) • H) ^ k))
      (NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • H)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (-(Complex.I * ((-t : ℝ) : ℂ)) • H))
  have hsum_adj' : HasSum (fun k : ℕ => ((Nat.factorial k : ℂ)⁻¹) •
        ((-(Complex.I * ((-t : ℝ) : ℂ)) • H) ^ k))
      (unitaryExp H t).adjoint := hsum_adj.congr_fun fun k => (hterm k).symm
  exact hsum_adj'.unique hsum_rhs

/-- `unitaryExp H t` is an isometry for self-adjoint `H`. -/
theorem unitaryExp_norm_apply {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H) (t : ℝ) (ψ : ℋ) :
    ‖unitaryExp H t ψ‖ = ‖ψ‖ := by
  have hsq : ‖unitaryExp H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hinv : unitaryExp H (-t) ∘L unitaryExp H t = 1 := by
      rw [← unitaryExp_add, neg_add_cancel, unitaryExp_zero]
    rw [← adjoint_inner_left (unitaryExp H t), unitaryExp_adjoint hsa]
    change (⟪(unitaryExp H (-t) ∘L unitaryExp H t) ψ, ψ⟫_ℂ).re = _
    rw [hinv]; rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

/-- Operator norm bound `‖unitaryExp H t‖ ≤ 1` for self-adjoint `H`. -/
theorem norm_unitaryExp_le_one {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H) (t : ℝ) :
    ‖unitaryExp H t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [unitaryExp_norm_apply hsa, one_mul]

/-- Strong operator derivative of `unitaryExp H`:
`d/dt exp(-i t H) = (-i H) ∘L exp(-i t H)`. -/
theorem hasDerivAt_unitaryExp {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (H : ℋ →L[ℂ] ℋ) (t : ℝ) :
    HasDerivAt (unitaryExp H) ((-(Complex.I • H)) ∘L unitaryExp H t) t := by
  let _ : NormedAlgebra ℝ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℝ ℂ (ℋ →L[ℂ] ℋ)
  let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  have heq : unitaryExp H = fun s : ℝ => NormedSpace.exp (s • (-(Complex.I • H))) := by
    ext s x; unfold unitaryExp
    congr 2; ext y
    simp only [smul_apply, neg_apply, neg_smul]
    rw [← Complex.coe_smul, smul_neg, smul_smul, mul_comm]
  rw [heq]
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) t
  refine hd.congr_deriv ?_
  have hcomm : Commute (t • (-(Complex.I • H))) (-(Complex.I • H)) :=
    (Commute.refl (-(Complex.I • H))).smul_left t
  exact (hcomm.exp_left).eq

/-- Semiclassical propagator `U_ℏ(t) = exp(-i t Op_ℏ^ℱ(F_H) / ℏ)`. -/
def semiclassicalProp (n : ℕ) (h : ℝ) (hh : 0 < h)
    (F_H : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume) (t : ℝ) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  unitaryExp (weylOpHSymp n h hh F_H hFH) (t / h)

/-! ### General `O(ℏ²)` semiclassical Egorov theorem -/

/-- **General `O(ℏ²)` Duhamel Egorov estimate** on any Hilbert space `ℋ`:
if `U(s) = exp(-i s H / ℏ)` with `H` bounded self-adjoint, and `A : ℝ → ℋ →L[ℂ] ℋ` satisfies
`‖(i/ℏ) [H, A(r)] - A'(r)‖ ≤ B`, then `‖U(-t) A(0) U(t) - A(t)‖ ≤ B |t|`. -/
theorem duhamel_egorov_bound {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H)
    {h : ℝ} (_hh : 0 < h) (A A' : ℝ → ℋ →L[ℂ] ℋ)
    (hAd : ∀ r, HasDerivAt A (A' r) r)
    {B : ℝ} (hB : 0 ≤ B)
    (hcomm : ∀ r, ‖(Complex.I / (h : ℂ)) • (H ∘L A r - A r ∘L H) - A' r‖ ≤ B)
    (t : ℝ) :
    ‖unitaryExp H (-t / h) ∘L A 0 ∘L unitaryExp H (t / h) - A t‖ ≤ B * |t| := by
  let U : ℝ → ℋ →L[ℂ] ℋ := fun s => unitaryExp H (s / h)
  have hUd : ∀ s, HasDerivAt U ((-(Complex.I / (h : ℂ)) • H) ∘L U s) s := fun s => by
    have h1 := (hasDerivAt_unitaryExp H (s / h)).scomp s ((hasDerivAt_id s).div_const h)
    refine h1.congr_deriv ?_
    ext ψ
    simp only [U, comp_apply, smul_apply, neg_apply, neg_smul, div_eq_mul_inv]
    rw [one_mul, ← Complex.coe_smul, smul_neg, smul_smul, Complex.ofReal_inv, mul_comm]
  have hUneg_d : ∀ s, HasDerivAt (fun s => U (-s))
      ((U (-s)) ∘L ((Complex.I / (h : ℂ)) • H)) s := fun s => by
    have h1 : HasDerivAt (U ∘ Neg.neg) (-((-(Complex.I / (h : ℂ)) • H) ∘L U (-s))) s := by
      simpa using (hUd (-s)).scomp s (hasDerivAt_neg s)
    have hcomm_HU : ((-(Complex.I / (h : ℂ)) • H) ∘L U (-s)) =
        U (-s) ∘L (-(Complex.I / (h : ℂ)) • H) := by
      let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
      have : Commute (-(Complex.I / (h : ℂ)) • H) (-(Complex.I * ((-s / h : ℝ) : ℂ)) • H) := by
        rw [Commute, SemiconjBy]; ext x
        simp only [mul_apply_eq_comp, smul_apply, map_smul]
        rw [smul_smul, smul_smul, mul_comm]
      exact this.exp_right.eq
    refine h1.congr_deriv ?_
    rw [hcomm_HU]; ext ψ; simp [U]
  let g : ℝ → ℋ →L[ℂ] ℋ := fun s => U (-s) ∘L A (t - s) ∘L U s
  have hg_d : ∀ s, HasDerivAt g
      (U (-s) ∘L ((Complex.I / (h : ℂ)) • (H ∘L A (t - s) - A (t - s) ∘L H) - A' (t - s)) ∘L
        U s) s := fun s => by
    let _ : NormedAlgebra ℝ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℝ ℂ (ℋ →L[ℂ] ℋ)
    have hAt : HasDerivAt (fun s => A (t - s)) (-(A' (t - s))) s := by
      have h1 : HasDerivAt (A ∘ fun s => t - s) (-(A' (t - s))) s := by
        simpa using (hAd (t - s)).scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      exact h1
    have hmid : HasDerivAt (fun s => A (t - s) * U s)
        (-(A' (t - s)) * U s + A (t - s) * ((-(Complex.I / (h : ℂ)) • H) * U s)) s :=
      hAt.mul (hUd s)
    have htot : HasDerivAt (fun s => U (-s) * (A (t - s) * U s))
        ((U (-s) * ((Complex.I / (h : ℂ)) • H)) * (A (t - s) * U s) +
          U (-s) * (-(A' (t - s)) * U s + A (t - s) * ((-(Complex.I / (h : ℂ)) • H) * U s))) s :=
      (hUneg_d s).mul hmid
    refine htot.congr_deriv (ContinuousLinearMap.ext fun ψ => ?_)
    simp only [mul_apply_eq_comp, add_apply, sub_apply, comp_apply, smul_apply, neg_apply,
      map_add, map_sub, map_neg, map_smul]
    module
  have hg_bd : ∀ s, ‖U (-s) ∘L
      ((Complex.I / (h : ℂ)) • (H ∘L A (t - s) - A (t - s) ∘L H) - A' (t - s)) ∘L U s‖ ≤ B :=
    fun s => by
      have hU1 : ‖U (-s)‖ ≤ 1 := norm_unitaryExp_le_one hsa _
      have hU2 : ‖U s‖ ≤ 1 := norm_unitaryExp_le_one hsa _
      calc ‖U (-s) ∘L _ ∘L U s‖
          ≤ ‖U (-s)‖ * ‖_ ∘L U s‖ := opNorm_comp_le _ _
        _ ≤ 1 * (‖_‖ * ‖U s‖) :=
            mul_le_mul hU1 (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (B * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hcomm (t - s)) hU2 (norm_nonneg _) hB) zero_le_one
        _ = B := by ring
  have hg0 : g 0 = A t := by ext ψ; simp [g, U, unitaryExp_zero]
  have hgt : g t = unitaryExp H (-t / h) ∘L A 0 ∘L unitaryExp H (t / h) := by
    simp [g, U]
  rw [← hgt, ← hg0]
  by_cases ht : 0 ≤ t
  · have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (s := Set.Icc 0 t) (x := 0) (y := t)
      (fun s _ => (hg_d s).hasDerivWithinAt) (fun s _ => hg_bd s)
      (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using hm
  · push Not at ht
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (s := Set.Icc t 0) (x := 0) (y := t)
      (fun s _ => (hg_d s).hasDerivWithinAt) (fun s _ => hg_bd s)
      (convex_Icc t 0) ⟨ht.le, le_rfl⟩ ⟨le_rfl, ht.le⟩
    simpa [Real.norm_eq_abs, abs_of_neg ht] using hm

/-- **General `O(ℏ²)` Semiclassical Egorov Theorem** on the symplectic Fourier side:
for a self-adjoint Hamiltonian `H_ℏ = Op_ℏ^ℱ(F_H)` and observable family `F(r)` solving the
Liouville equation `d/dr Op_ℏ^ℱ(F(r)) = Op_ℏ^ℱ(B_1(F_H, F(r)))` with uniform third symplectic
moment bound `C_3`,
`‖U_ℏ(-t) Op_ℏ^ℱ(F 0) U_ℏ(t) - Op_ℏ^ℱ(F t)‖ ≤ (ℏ² / 24) |t| (2π)^{-4n} C_3`. -/
theorem egorov_semiclassical_bound (n : ℕ) (h : ℝ) (hh : 0 < h)
    (F_H : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume)
    (hsa : (weylOpHSymp n h hh F_H hFH).adjoint = weylOpHSymp n h hh F_H hFH)
    (F : ℝ → Rn n × Rn n → ℂ) (hF : ∀ r, Integrable (F r) volume)
    (h1 : ∀ r, Integrable (moyalConvDeriv n 1 F_H (F r)) volume)
    (hLiouv : ∀ r, HasDerivAt (fun s => weylOpHSymp n h hh (F s) (hF s))
      (weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r)) r)
    (h3 : ∀ r, Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖) (volume.prod volume))
    {C3 : ℝ} (hC3 : 0 ≤ C3)
    (hM3 : ∀ r, ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖ ∂(volume.prod volume) ≤ C3)
    (t : ℝ) :
    ‖semiclassicalProp n h hh F_H hFH (-t) ∘L weylOpHSymp n h hh (F 0) (hF 0) ∘L
        semiclassicalProp n h hh F_H hFH t - weylOpHSymp n h hh (F t) (hF t)‖ ≤
      (h ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 := by
  have hB_nn : 0 ≤ (h ^ 2 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 := by positivity
  have hcomm : ∀ r,
      ‖(Complex.I / (h : ℂ)) •
          (weylOpHSymp n h hh F_H hFH ∘L weylOpHSymp n h hh (F r) (hF r) -
            weylOpHSymp n h hh (F r) (hF r) ∘L weylOpHSymp n h hh F_H hFH) -
        weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r)‖ ≤
      (h ^ 2 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 := fun r => by
    have hrew : (Complex.I / (h : ℂ)) •
          (weylOpHSymp n h hh F_H hFH ∘L weylOpHSymp n h hh (F r) (hF r) -
            weylOpHSymp n h hh (F r) (hF r) ∘L weylOpHSymp n h hh F_H hFH) -
        weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r) =
      (Complex.I / (h : ℂ)) •
        ((weylOpHSymp n h hh F_H hFH ∘L weylOpHSymp n h hh (F r) (hF r) -
            weylOpHSymp n h hh (F r) (hF r) ∘L weylOpHSymp n h hh F_H hFH) +
          (Complex.I * (h : ℂ)) • weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r)) := by
      rw [smul_add, smul_smul]
      have hc : (Complex.I / (h : ℂ)) * (Complex.I * (h : ℂ)) = -1 := by
        have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
        field_simp [hh_ne]; rw [sq]; exact Complex.I_mul_I
      rw [hc, neg_one_smul, sub_eq_add_neg]
    rw [hrew, norm_smul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have hst := (norm_weylOpHSymp_comm_sub_poisson_le hh hFH (hF r) (h1 r) (h3 r)).trans
      (mul_le_mul_of_nonneg_left (hM3 r) (by positivity))
    calc (1 / h) * ‖_‖ ≤ (1 / h) * ((h ^ 3 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) * C3) :=
          mul_le_mul_of_nonneg_left hst (by positivity)
      _ = (h ^ 2 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 := by field_simp [hh.ne']
  have hd := duhamel_egorov_bound hsa hh
    (fun r => weylOpHSymp n h hh (F r) (hF r))
    (fun r => weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r))
    hLiouv hB_nn hcomm t
  simpa [semiclassicalProp, mul_comm, mul_left_comm, mul_assoc] using hd

/-- **Theorem 4.3 (Exact Metaplectic & Semiclassical `O(ℏ²)` Egorov Theorem)**
(`thm:q2-egorov-theorem`): bundles exact harmonic-oscillator Egorov propagation, unitary
semiclassical propagator properties, and the general `O(ℏ²)` Egorov operator-norm bound. -/
theorem thm_egorov_theorem (n : ℕ) :
    (∀ (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (t : ℝ),
      (mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap ∘L
        weylOp1 n a ha ∘L
        (mehlerOp n t).toLinearIsometry.toContinuousLinearMap =
      weylOp1 n (fun z => a (hamFlow n (harmOscCl n) t z))
        (by
          have h : (fun z => a (hamFlow n (harmOscCl n) t z)) =
              a ∘ sympAction (harmRot n t) := funext fun z => by
            dsimp only [Function.comp_apply]; rw [hamFlow_harmOsc]
          rw [h]
          exact (measurePreserving_sympAction_harmRot n t).integrable_comp_of_integrable ha)) ∧
    (∀ (h : ℝ) (hh : 0 < h) (F_H : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume),
      (weylOpHSymp n h hh F_H hFH).adjoint = weylOpHSymp n h hh F_H hFH →
      (∀ t ψ, ‖semiclassicalProp n h hh F_H hFH t ψ‖ = ‖ψ‖) ∧
      (∀ t, (semiclassicalProp n h hh F_H hFH t).adjoint =
        semiclassicalProp n h hh F_H hFH (-t)) ∧
      (∀ (F : ℝ → Rn n × Rn n → ℂ) (hF : ∀ r, Integrable (F r) volume)
        (h1 : ∀ r, Integrable (moyalConvDeriv n 1 F_H (F r)) volume),
        (∀ r, HasDerivAt (fun s => weylOpHSymp n h hh (F s) (hF s))
          (weylOpHSymp n h hh (moyalConvDeriv n 1 F_H (F r)) (h1 r)) r) →
        (∀ r, Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖) (volume.prod volume)) →
        ∀ {C3 : ℝ}, 0 ≤ C3 →
        (∀ r, ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖ ∂(volume.prod volume) ≤ C3) →
        ∀ t : ℝ,
          ‖semiclassicalProp n h hh F_H hFH (-t) ∘L weylOpHSymp n h hh (F 0) (hF 0) ∘L
              semiclassicalProp n h hh F_H hFH t - weylOpHSymp n h hh (F t) (hF t)‖ ≤
            (h ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3)) :=
  ⟨fun a ha t => egorov_harmOsc_exact n a ha t,
   fun h hh F_H hFH hsa =>
     ⟨fun t ψ => unitaryExp_norm_apply hsa (t / h) ψ,
      fun t => by simpa [semiclassicalProp, neg_div] using unitaryExp_adjoint hsa (t / h),
      fun F hF h1 hLiouv h3 _ hC3 hM3 t =>
        egorov_semiclassical_bound n h hh F_H hFH hsa F hF h1 hLiouv h3 hC3 hM3 t⟩⟩

end BotgeQuantum2Lean.SpectralAsymptotics
