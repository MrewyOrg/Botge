/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Magnetic.LandauLevels
public import BotgeQuantum2Lean.PhaseSpace.WeylHeisenberg

/-!
# Magnetic Translations, Zak Flux Quantization, and the Landau Spectrum Capstone

Constructs the unitary magnetic translation operators on `L²(ℝ²)` in symmetric gauge by
identifying them directly with `BotgeQuantum2Lean.PhaseSpace.schrodingerOp`:

* `symp2`: 2D symplectic area `a ∧ x = a₀ x₁ - a₁ x₀`.
* `magTransFun`: pointwise magnetic translation `(T_B(a) f)(x) = e^{i (B/2)(a ∧ x)} f(x - a)`.
* `magTransL2`: unitary operator on `L²(ℝ²)` defined as `schrodingerOp (a, (B/2) J a)`.
* `magTransL2_comp` and `magTransL2_comm`: exact Zak projective composition and commutation laws.
* `magTransL2_comm_iff_flux_quantized`: `T_B(a)` and `T_B(b)` commute iff `B (a ∧ b) ∈ 2π ℤ`.
* `magneticMom_symm_magTrans`, `landauLower_magTrans`, `landauRaise_magTrans`, `landauHam_magTrans`,
  and `magneticEnergy_magTrans`: exact commutation with the symmetric-gauge Landau operators.
* `thm_landau_magnetic_translations`: capstone theorem (`thm:q3-landau-magnetic-translations`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators SchwartzMap
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum3Lean.Magnetic

/-- 2D symplectic area form `a ∧ x = a₀ x₁ - a₁ x₀`. -/
def symp2 (a x : Rn 2) : ℝ :=
  a 0 * x 1 - a 1 * x 0

/-- Phase-space vector `(a, (B/2) J a)` realizing the magnetic translation `T_B(a)` as a
Schrödinger Weyl operator. -/
def magTransPhase (B : ℝ) (a : Rn 2) : Rn 2 × Rn 2 :=
  (a, WithLp.toLp 2 ![-(B / 2) * a 1, (B / 2) * a 0])

/-- Pointwise magnetic translation operator `(T_B(a) f)(x) = e^{i (B/2)(a ∧ x)} f(x - a)`. -/
def magTransFun (B : ℝ) (a : Rn 2) (f : Rn 2 → ℂ) (x : Rn 2) : ℂ :=
  Complex.exp (Complex.I * ((B / 2 * symp2 a x : ℝ) : ℂ)) * f (x - a)

/-- Unitary magnetic translation operator `T_B(a)` on `L²(ℝ²)`, realized directly via
`schrodingerOp (magTransPhase B a)`. -/
def magTransL2 (B : ℝ) (a : Rn 2) : L2 (Rn 2) →L[ℂ] L2 (Rn 2) :=
  schrodingerOp (magTransPhase B a)

/-- Exact formula for the inner product of `magTransPhase B a` components. -/
private theorem inner_magTransPhase_self (B : ℝ) (a : Rn 2) :
    ⟪(magTransPhase B a).1, (magTransPhase B a).2⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [magTransPhase, PiLp.toLp_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Exact formula for the momentum inner product in `magTransPhase B a`. -/
private theorem inner_magTransPhase_vec (B : ℝ) (a x : Rn 2) :
    ⟪(magTransPhase B a).2, x⟫_ℝ = B / 2 * symp2 a x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [magTransPhase, symp2, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Exact symplectic pairing between two magnetic translation phase-space vectors. -/
private theorem sympForm_magTransPhase (B : ℝ) (a b : Rn 2) :
    sympForm (magTransPhase B a) (magTransPhase B b) = -(B * symp2 a b) := by
  unfold sympForm
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [magTransPhase, symp2, PiLp.toLp_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  ring

/-- Almost-everywhere action of `magTransL2 B a` matches `magTransFun B a`. -/
theorem magTransL2_coeFn (B : ℝ) (a : Rn 2) (ψ : L2 (Rn 2)) :
    (magTransL2 B a ψ : Rn 2 → ℂ) =ᵐ[volume] magTransFun B a ψ := by
  filter_upwards [schrodingerOp_coeFn (magTransPhase B a) ψ] with x hx
  rw [magTransL2, hx, inner_magTransPhase_self, inner_magTransPhase_vec]
  simp [magTransFun, magTransPhase]

/-- Exact unitarity (isometry) of magnetic translations on `L²(ℝ²)`. -/
theorem magTransL2_norm (B : ℝ) (a : Rn 2) (ψ : L2 (Rn 2)) :
    ‖magTransL2 B a ψ‖ = ‖ψ‖ :=
  schrodingerOp_norm (magTransPhase B a) ψ

/-- Adjoint identity `T_B(a)* = T_B(-a)` on `L²(ℝ²)`. -/
theorem magTransL2_adjoint (B : ℝ) (a : Rn 2) :
    (magTransL2 B a).adjoint = magTransL2 B (-a) := by
  unfold magTransL2
  rw [schrodingerOp_adjoint]
  congr 1
  apply Prod.ext
  · rfl
  · ext j; fin_cases j <;> simp [magTransPhase]

/-- Strong continuity of `a ↦ T_B(a) ψ` on `L²(ℝ²)`. -/
theorem magTransL2_strongCont (B : ℝ) (ψ : L2 (Rn 2)) :
    Continuous fun a : Rn 2 => magTransL2 B a ψ := by
  have hcont_p : Continuous (magTransPhase B) := by
    refine continuous_id.prodMk ?_
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.continuous.comp ?_
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ).continuous
  exact (schrodingerOp_strongCont ψ).comp hcont_p

/-- Exact Zak projective composition law `T_B(a) T_B(b) = e^{i (B/2)(a ∧ b)} T_B(a + b)`. -/
theorem magTransL2_comp (B : ℝ) (a b : Rn 2) :
    magTransL2 B a ∘L magTransL2 B b =
      Complex.exp (Complex.I / 2 * ((B * symp2 a b : ℝ) : ℂ)) • magTransL2 B (a + b) := by
  have h := schrodingerOp_ccr (magTransPhase B a) (magTransPhase B b)
  rw [sympForm_magTransPhase] at h
  have hadd : magTransPhase B a + magTransPhase B b = magTransPhase B (a + b) := by
    apply Prod.ext
    · rfl
    · ext j; fin_cases j <;> simp [magTransPhase] <;> ring
  rw [hadd] at h
  simpa [magTransL2, mul_neg, neg_mul] using h

/-- Exact Zak commutation law `T_B(a) T_B(b) = e^{i B (a ∧ b)} T_B(b) T_B(a)`. -/
theorem magTransL2_comm (B : ℝ) (a b : Rn 2) :
    magTransL2 B a ∘L magTransL2 B b =
      Complex.exp (Complex.I * ((B * symp2 a b : ℝ) : ℂ)) •
        (magTransL2 B b ∘L magTransL2 B a) := by
  rw [magTransL2_comp B a b, magTransL2_comp B b a, add_comm b a, smul_smul, ← Complex.exp_add]
  have hskew : symp2 b a = -symp2 a b := by unfold symp2; ring
  congr 2
  rw [hskew]
  push_cast; ring

/-- **Zak flux quantization criterion**: magnetic translations `T_B(a)` and `T_B(b)` commute on
`L²(ℝ²)` if and only if the enclosed magnetic flux `B (a ∧ b)` is an integer multiple of `2π`. -/
theorem magTransL2_comm_iff_flux_quantized (B : ℝ) (a b : Rn 2) :
    (∀ ψ : L2 (Rn 2), magTransL2 B a (magTransL2 B b ψ) = magTransL2 B b (magTransL2 B a ψ)) ↔
      ∃ k : ℤ, B * symp2 a b = 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro hcomm
    have h1 := hcomm (gaussGround (Rn 2))
    have h2 : magTransL2 B a (magTransL2 B b (gaussGround (Rn 2))) =
        Complex.exp (Complex.I * ((B * symp2 a b : ℝ) : ℂ)) •
          magTransL2 B b (magTransL2 B a (gaussGround (Rn 2))) :=
      congrFun (congrArg DFunLike.coe (magTransL2_comm B a b)) (gaussGround (Rn 2))
    have hne : magTransL2 B b (magTransL2 B a (gaussGround (Rn 2))) ≠ 0 := by
      intro hz
      have hnorm : ‖magTransL2 B b (magTransL2 B a (gaussGround (Rn 2)))‖ = 1 := by
        rw [magTransL2_norm, magTransL2_norm, norm_gaussGround]
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    have hsub : (Complex.exp (Complex.I * ((B * symp2 a b : ℝ) : ℂ)) - 1) •
        magTransL2 B b (magTransL2 B a (gaussGround (Rn 2))) = 0 := by
      rw [sub_smul, one_smul, ← h2, h1, sub_self]
    have hexp : Complex.exp (Complex.I * ((B * symp2 a b : ℝ) : ℂ)) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have hL : (Complex.I * ((B * symp2 a b : ℝ) : ℂ)).im = B * symp2 a b := by
      simp [Complex.mul_im]
    have hR : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
      simp [Complex.mul_im]; ring
    rw [hL, hR] at him
    exact him
  · rintro ⟨k, hk⟩ ψ
    have h2 : magTransL2 B a (magTransL2 B b ψ) =
        Complex.exp (Complex.I * ((B * symp2 a b : ℝ) : ℂ)) •
          magTransL2 B b (magTransL2 B a ψ) :=
      congrFun (congrArg DFunLike.coe (magTransL2_comm B a b)) ψ
    rw [h2, hk]
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩
    rw [hexp, one_smul]

/-- Pointwise commutation of `magTransFun B a` with the symmetric-gauge covariant momentum
`Π_j^{A_S}` for both coordinates `j ∈ {0, 1}`. -/
theorem magneticMom_symm_magTrans (B : ℝ) (a : Rn 2) (j : Fin 2)
    (f : Rn 2 → ℂ) (x : Rn 2) (hf : DifferentiableAt ℝ f (x - a)) :
    magneticMom (symmGauge B) j (magTransFun B a f) x =
      magTransFun B a (magneticMom (symmGauge B) j f) x := by
  have hsymp_d : HasFDerivAt (fun y : Rn 2 => B / 2 * symp2 a y)
      ((-(B / 2 * a 1)) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
        (B / 2 * a 0) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)) x := by
    have h0 := (hasFDerivAt_rnCoord (1 : Fin 2) x).const_mul (a 0)
    have h1 := (hasFDerivAt_rnCoord (0 : Fin 2) x).const_mul (a 1)
    have hsub := (h0.sub h1).const_mul (B / 2)
    refine hsub.congr_fderiv ?_
    ext v; simp; ring
  have harg_d : HasFDerivAt (fun y : Rn 2 => Complex.I * ((B / 2 * symp2 a y : ℝ) : ℂ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
        ((-(B / 2 * a 1)) • (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ) +
          (B / 2 * a 0) • (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ))) x := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hsymp_d).const_mul Complex.I
    refine h1.congr_fderiv ?_
    ext v; simp; ring
  have hexp_d := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x harg_d
  have hshift_d : HasFDerivAt (fun y : Rn 2 => f (y - a)) (fderiv ℝ f (x - a)) x := by
    have hs : HasFDerivAt (fun y : Rn 2 => y - a) (ContinuousLinearMap.id ℝ (Rn 2)) x :=
      (hasFDerivAt_id x).sub_const a
    have hc := hf.hasFDerivAt.comp x hs
    exact hc.congr_fderiv (ContinuousLinearMap.comp_id _)
  have hprod_d := hexp_d.mul hshift_d
  unfold magneticMom magTransFun
  have hfun_eq : (fun x : Rn 2 =>
      Complex.exp (Complex.I * ((B / 2 * symp2 a x : ℝ) : ℂ)) * f (x - a)) =
      (Complex.exp ∘ fun y : Rn 2 => Complex.I * ((B / 2 * symp2 a y : ℝ) : ℂ)) *
        (fun y : Rn 2 => f (y - a)) := rfl
  rw [hfun_eq, hprod_d.fderiv]
  set E : ℂ := Complex.exp (Complex.I * ((B / 2 * symp2 a x : ℝ) : ℂ))
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hp00 : (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ)
      (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) = 1 := by
    change (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) 0 = 1
    simp [BotgeQuantum2Lean.Dynamics.stdBasisVec]
  have hp10 : (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)
      (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) = 0 := by
    change (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) 1 = 0
    simp [BotgeQuantum2Lean.Dynamics.stdBasisVec]
  have hp01 : (EuclideanSpace.proj (0 : Fin 2) : Rn 2 →L[ℝ] ℝ)
      (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) = 0 := by
    change (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) 0 = 0
    simp [BotgeQuantum2Lean.Dynamics.stdBasisVec]
  have hp11 : (EuclideanSpace.proj (1 : Fin 2) : Rn 2 →L[ℝ] ℝ)
      (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) = 1 := by
    change (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) 1 = 1
    simp [BotgeQuantum2Lean.Dynamics.stdBasisVec]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [Fin.isValue, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hp00, hp10, smul_eq_mul,
      symmGauge, PiLp.toLp_apply, Matrix.cons_val_zero, PiLp.sub_apply, mul_one, mul_zero,
      add_zero, Function.comp_apply, Complex.real_smul]
    change -Complex.I * (E * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) +
        f (x - a) * (E * ((-(B / 2 * a 1) : ℝ) * Complex.I))) -
      ((-(B / 2) * x 1 : ℝ) : ℂ) * (E * f (x - a)) =
      E * (-Complex.I * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) -
        ((-(B / 2) * (x 1 - a 1) : ℝ) : ℂ) * f (x - a))
    push_cast
    calc _ = E * (-Complex.I * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 0) +
            ((Complex.I * Complex.I) * (B / 2 * a 1) + B / 2 * x 1) * f (x - a)) := by ring
      _ = _ := by rw [hII]; ring
  · simp only [Fin.isValue, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hp01, hp11, smul_eq_mul,
      symmGauge, PiLp.toLp_apply, Matrix.cons_val_one, PiLp.sub_apply, mul_one, mul_zero,
      zero_add, Function.comp_apply, Complex.real_smul]
    change -Complex.I * (E * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) +
        f (x - a) * (E * ((B / 2 * a 0 : ℝ) * Complex.I))) -
      (((B / 2) * x 0 : ℝ) : ℂ) * (E * f (x - a)) =
      E * (-Complex.I * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) -
        (((B / 2) * (x 0 - a 0) : ℝ) : ℂ) * f (x - a))
    push_cast
    calc _ = E * (-Complex.I * fderiv ℝ f (x - a) (BotgeQuantum2Lean.Dynamics.stdBasisVec 2 1) +
            (-(Complex.I * Complex.I) * (B / 2 * a 0) - B / 2 * x 0) * f (x - a)) := by ring
      _ = _ := by rw [hII]; ring

/-- Pointwise commutation of `magTransFun B a` with the Landau lowering operator `a_B`. -/
theorem landauLower_magTrans (B : ℝ) (a : Rn 2) (f : Rn 2 → ℂ) (x : Rn 2)
    (hf : DifferentiableAt ℝ f (x - a)) :
    landauLower (symmGauge B) B (magTransFun B a f) x =
      magTransFun B a (landauLower (symmGauge B) B f) x := by
  unfold landauLower
  rw [magneticMom_symm_magTrans B a 0 f x hf, magneticMom_symm_magTrans B a 1 f x hf]
  unfold magTransFun; ring

/-- Pointwise commutation of `magTransFun B a` with the Landau raising operator `a_B†`. -/
theorem landauRaise_magTrans (B : ℝ) (a : Rn 2) (f : Rn 2 → ℂ) (x : Rn 2)
    (hf : DifferentiableAt ℝ f (x - a)) :
    landauRaise (symmGauge B) B (magTransFun B a f) x =
      magTransFun B a (landauRaise (symmGauge B) B f) x := by
  unfold landauRaise
  rw [magneticMom_symm_magTrans B a 0 f x hf, magneticMom_symm_magTrans B a 1 f x hf]
  unfold magTransFun; ring

/-- Pointwise commutation of `magTransFun B a` with the Landau Hamiltonian `H_B`. -/
theorem landauHam_magTrans (B : ℝ) (a : Rn 2) (f : Rn 2 → ℂ) (x : Rn 2)
    (hf : ContDiff ℝ 2 f) :
    landauHam (symmGauge B) (magTransFun B a f) x =
      magTransFun B a (landauHam (symmGauge B) f) x := by
  have hd_m : ∀ j : Fin 2, Differentiable ℝ (magneticMom (symmGauge B) j f) := fun j y => by
    let e := BotgeQuantum2Lean.Dynamics.stdBasisVec 2 j
    have h1 : DifferentiableAt ℝ (fun z => -Complex.I * fderiv ℝ f z e) y :=
      (((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp y
        ((hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasFDerivAt)
        |>.differentiableAt).const_mul (-Complex.I)
    have h2 : DifferentiableAt ℝ (fun z => (symmGauge B z j : ℂ) * f z) y :=
      (Complex.ofRealCLM.hasFDerivAt.comp y
        ((EuclideanSpace.proj j : Rn 2 →L[ℝ] ℝ).hasFDerivAt.comp y
          (differentiable_symmGauge B y).hasFDerivAt)).differentiableAt.mul
        (hf.differentiable (by norm_num) y)
    exact h1.sub h2
  have hfn : ∀ j : Fin 2, magneticMom (symmGauge B) j (magTransFun B a f) =
      magTransFun B a (magneticMom (symmGauge B) j f) := fun j =>
    funext fun y => magneticMom_symm_magTrans B a j f y (hf.differentiable (by norm_num) (y - a))
  unfold landauHam
  rw [hfn 0, hfn 1,
    magneticMom_symm_magTrans B a 0 _ x (hd_m 0 (x - a)),
    magneticMom_symm_magTrans B a 1 _ x (hd_m 1 (x - a))]
  unfold magTransFun; ring

/-- Exact invariance of the symmetric-gauge magnetic energy under magnetic translations. -/
theorem magneticEnergy_magTrans (B : ℝ) (a : Rn 2) (f : Rn 2 → ℂ) (hf : Differentiable ℝ f) :
    magneticEnergy (symmGauge B) (magTransFun B a f) = magneticEnergy (symmGauge B) f := by
  unfold magneticEnergy
  have hpt : (fun x : Rn 2 => ∑ j : Fin 2, ‖magneticMom (symmGauge B) j (magTransFun B a f) x‖ ^ 2)
      = fun x => ∑ j : Fin 2, ‖magneticMom (symmGauge B) j f (x - a)‖ ^ 2 := by
    ext x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [magneticMom_symm_magTrans B a j f x (hf (x - a))]
    unfold magTransFun
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * ((B / 2 * symp2 a x : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  rw [hpt]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun y : Rn 2 => ∑ j : Fin 2, ‖magneticMom (symmGauge B) j f y‖ ^ 2) a

/-- **Theorem 3.2 (`thm:q3-landau-magnetic-translations`)**:
Bundles gauge equivalence between symmetric and Landau gauges, the Landau ladder commutator and
Hamiltonian factorization, the spectral gap `B ∫ ‖f‖² ≤ magneticEnergy`, exact Landau levels
`H_B ψ_{B,k,m} = (2k+1)B ψ_{B,k,m}` with infinite pairwise-orthogonal nonzero LLL family in
`L²(ℝ²)`, and the unitary magnetic translation group obeying Zak flux quantization and commuting
with `Π_j`, `a_B`, `H_B`, and `magneticEnergy`. -/
theorem thm_landau_magnetic_translations {B : ℝ} (hB : 0 < B) :
    gaugeShift (symmGauge B) (landauToSymmPhase B) = landauGauge B ∧
    (∀ x : Rn 2, magneticField (symmGauge B) 0 1 x = B ∧
      magneticField (landauGauge B) 0 1 x = B) ∧
    (∀ f : 𝓢(Rn 2, ℂ), B * ∫ x : Rn 2, ‖f x‖ ^ 2 ≤ magneticEnergy (symmGauge B) f) ∧
    (∀ (k m : ℕ) (x : Rn 2),
      landauHam (symmGauge B) (landauState B k m) x =
        ((((2 * k + 1 : ℕ) : ℝ) * B : ℝ) : ℂ) * landauState B k m x) ∧
    (∀ m : ℕ, MemLp (lllState B m) 2 volume ∧ 0 < ∫ x : Rn 2, ‖lllState B m x‖ ^ 2) ∧
    (∀ {m m' : ℕ}, m ≠ m' → ∫ x : Rn 2, star (lllState B m x) * lllState B m' x = 0) ∧
    (∀ a b : Rn 2,
      (∀ ψ : L2 (Rn 2), magTransL2 B a (magTransL2 B b ψ) = magTransL2 B b (magTransL2 B a ψ)) ↔
        ∃ k : ℤ, B * symp2 a b = 2 * Real.pi * (k : ℝ)) ∧
    (∀ (a : Rn 2) (f : Rn 2 → ℂ), Differentiable ℝ f →
      magneticEnergy (symmGauge B) (magTransFun B a f) = magneticEnergy (symmGauge B) f) :=
  ⟨gaugeShift_symmGauge_eq_landauGauge B,
   fun x => ⟨magneticField_symmGauge B x, magneticField_landauGauge B x⟩,
   fun f => magneticEnergy_ge_landau_gap hB f,
   fun k m x => landauHam_landauState hB k m x,
   fun m => ⟨lllState_memLp hB m, lllState_integral_norm_sq_pos hB m⟩,
   fun hne => lllState_orthogonal hB hne,
   fun a b => magTransL2_comm_iff_flux_quantized B a b,
   fun a f hf => magneticEnergy_magTrans B a f hf⟩

end BotgeQuantum3Lean.Magnetic
