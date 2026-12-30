/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.Metaplectic
public import BotgeQuantum2Lean.Core.StoneTheorem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Oscillatory Mehler Propagator and Quantum Harmonic Oscillator

Formalizes the metaplectic harmonic-oscillator propagator on `L²(ℝⁿ)`:

* `harmRot n t`: symplectic rotation `[[cos t I, sin t I], [-sin t I, cos t I]]`.
* `mehlerOp n t`, `mehlerMetaplectic n t`, and `mehlerGroup n`: global unitary Mehler
  propagator, exact ground-state phase `e^{-i n t / 2} g₀`, strong continuity, and group law.
* `harmOscHamiltonian n`: self-adjoint Stone generator with ground-state energy `n / 2`.
* `mehlerOp_two_pi`: Maslov double-cover sign `mehlerOp n (2 * π) ψ = (-1)^n • ψ`.
* `thm_metaplectic_mehler`: bundled theorem mapped to `thm:q2-metaplectic-mehler`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal BigOperators Matrix
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.PhaseSpace

/-! ### Oscillatory Mehler propagator and quantum harmonic oscillator -/

section Mehler

/-- Symplectic harmonic-oscillator rotation `[[cos t I, sin t I], [-sin t I, cos t I]]`. -/
def harmRot (n : ℕ) (t : ℝ) : Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨Matrix.fromBlocks (Real.cos t • 1) (Real.sin t • 1) (-(Real.sin t • 1)) (Real.cos t • 1), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp [smul_smul, mul_comm], by simp [smul_smul, mul_comm], ?_⟩
    simp only [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, Matrix.mul_one, smul_neg, sub_neg_eq_add, smul_smul]
    rw [← add_smul, show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by
      nlinarith [Real.cos_sq_add_sin_sq t], one_smul]⟩

theorem harmRot_zero (n : ℕ) : harmRot n 0 = 1 := by
  apply Subtype.ext
  simp [harmRot, Matrix.fromBlocks_one]

theorem harmRot_add (n : ℕ) (t₁ t₂ : ℝ) : harmRot n (t₁ + t₂) = harmRot n t₁ * harmRot n t₂ := by
  apply Subtype.ext
  change Matrix.fromBlocks _ _ _ _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_neg, smul_smul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, ← sub_smul, Real.cos_add]; congr 1; ring
  · rw [← add_smul, Real.sin_add]; congr 1; ring
  · simp only [← neg_smul, ← add_smul, Real.sin_add]; congr 1; ring
  · simp only [← neg_smul, ← add_smul, Real.cos_add]; congr 1; ring

theorem harmRot_neg (n : ℕ) (t : ℝ) : harmRot n (-t) = (harmRot n t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← harmRot_add, neg_add_cancel, harmRot_zero])

/-- The invertible scalar matrix `r • I` for `r ≠ 0`. -/
def scalarMatUnit (n : ℕ) (r : ℝ) (hr : r ≠ 0) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := r • 1
  inv := r⁻¹ • 1
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hr, one_smul]
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

/-- Unitary Mehler propagator `U(t) = e^{-i t H_osc}` on `L²(ℝⁿ)` defined globally for all
`t ∈ ℝ` via the metaplectic factorization. -/
def mehlerOp (n : ℕ) (t : ℝ) : L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n) :=
  if hsin : Real.sin t = 0 then
    let k : ℤ := ⌊t / Real.pi + 1 / 2⌋
    let phase : ℂ := Complex.exp (-Complex.I * (Real.pi * (n : ℂ) * (k : ℂ) / 2))
    let sign : ℝ := (-1 : ℝ) ^ k
    (dilateL2 (scaleEquiv (Rn n) sign (zpow_ne_zero k (by norm_num)))).trans
      (mulPhaseL2 (fun _ => phase) continuous_const (fun _ => by rw [Complex.norm_exp]; simp))
  else
    let k : ℤ := ⌊t / Real.pi⌋
    let phase : ℂ := Complex.exp (-Complex.I * ((Real.pi * (n : ℂ) / 4) +
      Real.pi * (n : ℂ) * (k : ℂ) / 2))
    let cotT : ℝ := Real.cos t / Real.sin t
    let C : Matrix (Fin n) (Fin n) ℝ := cotT • 1
    (chirpOp C).trans ((physFourier (Rn n)).trans
      ((dilateL2 (scaleEquiv (Rn n) (Real.sin t) hsin)).trans
        ((chirpOp C).trans
          (mulPhaseL2 (fun _ => phase) continuous_const
            (fun _ => by rw [Complex.norm_exp]; simp)))))

/-- `mehlerOp n t` covers the harmonic rotation `harmRot n t` in `Mpᶜ(2n)`. -/
def mehlerMetaplectic (n : ℕ) (t : ℝ) : MetaplecticExtended n :=
  if hsin : Real.sin t = 0 then
    let k : ℤ := ⌊t / Real.pi + 1 / 2⌋
    let phase : ℂ := Complex.exp (-Complex.I * (Real.pi * (n : ℂ) * (k : ℂ) / 2))
    let sign : ℝ := (-1 : ℝ) ^ k
    { op := mehlerOp n t
      symp := harmRot n t
      cov := fun z ψ => by
        have ht : t = (k : ℝ) * Real.pi := by
          have := Real.sin_eq_zero_iff.mp hsin
          obtain ⟨m, hm⟩ := this
          have hmk : k = m := by
            dsimp only [k]
            rw [← hm, mul_div_cancel_right₀ _ Real.pi_pos.ne']
            exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          rw [hmk]; exact hm.symm
        have hcos : Real.cos t = sign := by
          rw [ht]; exact Real.cos_int_mul_pi k
        have hrot : harmRot n t =
            sympDil (scalarMatUnit n sign (zpow_ne_zero k (by norm_num))) := by
          apply Subtype.ext
          rw [show (harmRot n t : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
            Matrix.fromBlocks (Real.cos t • 1) (Real.sin t • 1)
              (-(Real.sin t • 1)) (Real.cos t • 1) from rfl,
            show (sympDil (scalarMatUnit n sign (zpow_ne_zero k (by norm_num))) :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
              Matrix.fromBlocks (sign • 1) 0 0 ((sign⁻¹ • 1)ᵀ) from rfl]
          rw [hsin, hcos, Matrix.fromBlocks_inj]
          have hinv : sign⁻¹ = sign := by
            dsimp only [sign]
            have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
              rw [← zpow_natCast, ← zpow_mul, show k * (2 : ℕ) = 2 * k by ring, zpow_mul]
              norm_num
            exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq)
          refine ⟨rfl, by simp, by simp, by simp [hinv]⟩
        have hdil := (metaplecticDil (scalarMatUnit n sign (zpow_ne_zero k (by norm_num)))).cov z ψ
        have hme : matrixToEquiv (scalarMatUnit n sign (zpow_ne_zero k (by norm_num))) =
            scaleEquiv (Rn n) sign (zpow_ne_zero k (by norm_num)) := by
          ext x j
          change (Matrix.mulVec (sign • (1 : Matrix (Fin n) (Fin n) ℝ)) (⇑x)) j = (sign • x) j
          simp [Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [mehlerOp, dite_eq_left hsin, LinearIsometryEquiv.trans_apply, hrot]
        rw [show dilateL2 (scaleEquiv (Rn n) sign _) =
          dilateL2 (matrixToEquiv (scalarMatUnit n sign _)) by rw [hme]]
        change mulPhaseL2 (fun _ => phase) _ _
          ((metaplecticDil (scalarMatUnit n sign _)).op ((schrodingerWeyl (Rn n)).op z ψ)) = _
        rw [hdil]
        apply L2_ext_ae
        rw [schrodingerWeyl_op]
        set w := sympAction
          (metaplecticDil (scalarMatUnit n sign (zpow_ne_zero k (by norm_num)))).symp z
        set φ := (metaplecticDil (scalarMatUnit n sign (zpow_ne_zero k (by norm_num)))).op ψ
        filter_upwards [mulPhaseL2_coeFn (fun _ : Rn n => phase) continuous_const
            (fun _ => by rw [Complex.norm_exp]; simp) (schrodingerOp w φ),
          schrodingerOp_coeFn w φ,
          schrodingerOp_coeFn w (mulPhaseL2 (fun _ : Rn n => phase) continuous_const
            (fun _ => by rw [Complex.norm_exp]; simp) φ),
          (measurePreserving_sub_right volume w.1).quasiMeasurePreserving.ae_eq_comp
            (mulPhaseL2_coeFn (fun _ : Rn n => phase) continuous_const
              (fun _ => by rw [Complex.norm_exp]; simp) φ)] with x hx1 hx2 hx3 hx4
        dsimp only [Function.comp_apply] at hx4
        change (mulPhaseL2 (fun _ : Rn n => phase) _ _ (schrodingerOp w φ)) x =
          (schrodingerOp w (mulPhaseL2 (fun _ : Rn n => phase) _ _ φ)) x
        rw [hx1, hx2, hx3, hx4]; ring }
  else
    let k : ℤ := ⌊t / Real.pi⌋
    let phase : ℂ := Complex.exp (-Complex.I * ((Real.pi * (n : ℂ) / 4) +
      Real.pi * (n : ℂ) * (k : ℂ) / 2))
    let cotT : ℝ := Real.cos t / Real.sin t
    let C : Matrix (Fin n) (Fin n) ℝ := cotT • 1
    let Mcore : MetaplecticExtended n :=
      metaplecticChirp C (by simp [C]) *
        (metaplecticDil (scalarMatUnit n (Real.sin t) hsin) *
          (metaplecticFourierNeg n * metaplecticChirp C (by simp [C])))
    have hsymp : Mcore.symp = harmRot n t := by
      apply Subtype.ext
      have hJinv : ((↑((SymplecticGroup.symJ (Fin n) ℝ)⁻¹)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
          Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
        rw [SymplecticGroup.coe_inv', SymplecticGroup.coe_J]
        have h : Matrix.J (Fin n) ℝ * (-Matrix.J (Fin n) ℝ) = 1 := by
          rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
        rw [Matrix.inv_eq_right_inv h]
        simp [Matrix.J, Matrix.fromBlocks_neg]
      have hlhs : (Mcore.symp : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
          Matrix.fromBlocks 1 0 C 1 *
            (Matrix.fromBlocks (Real.sin t • 1) 0 0 (((Real.sin t)⁻¹ • 1)ᵀ) *
              (Matrix.fromBlocks 0 1 (-1) 0 * Matrix.fromBlocks 1 0 C 1)) := by
        have hm : (Mcore.symp : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
            Matrix.fromBlocks 1 0 C 1 *
              (Matrix.fromBlocks (Real.sin t • 1) 0 0 (((Real.sin t)⁻¹ • 1)ᵀ) *
                ((↑((SymplecticGroup.symJ (Fin n) ℝ)⁻¹) :
                  Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * Matrix.fromBlocks 1 0 C 1)) := rfl
        rw [hm, hJinv]
      rw [hlhs]
      rw [show (harmRot n t : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        Matrix.fromBlocks (Real.cos t • 1) (Real.sin t • 1)
          (-(Real.sin t • 1)) (Real.cos t • 1) from rfl]
      simp only [Matrix.transpose_smul, Matrix.transpose_one]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [C, cotT, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        smul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, rfl, ?_, ?_⟩
      · congr 1; field_simp [hsin]
      · rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, ← neg_smul]
        congr 1
        have hsq := Real.cos_sq_add_sin_sq t
        field_simp [hsin]; linarith
      · congr 1; field_simp [hsin]
    { op := mehlerOp n t
      symp := harmRot n t
      cov := fun z ψ => by
        have hme : matrixToEquiv (scalarMatUnit n (Real.sin t) hsin) =
            scaleEquiv (Rn n) (Real.sin t) hsin := by
          ext x j
          change (Matrix.mulVec (Real.sin t • (1 : Matrix (Fin n) (Fin n) ℝ)) (⇑x)) j =
            (Real.sin t • x) j
          simp [Matrix.smul_mulVec, Matrix.one_mulVec]
        have hphase_comm : ∀ (w : Rn n × Rn n) (u : L2 (Rn n)),
            mulPhaseL2 (fun _ => phase) continuous_const
              (fun _ => by rw [Complex.norm_exp]; simp) ((schrodingerWeyl (Rn n)).op w u) =
            (schrodingerWeyl (Rn n)).op w
              (mulPhaseL2 (fun _ => phase) continuous_const
                (fun _ => by rw [Complex.norm_exp]; simp) u) := by
          intro w u
          apply L2_ext_ae
          filter_upwards [mulPhaseL2_coeFn (fun _ => phase) _ _ _,
            schrodingerOp_coeFn w u,
            schrodingerOp_coeFn w _,
            (measurePreserving_sub_right volume w.1).quasiMeasurePreserving.ae_eq_comp
              (mulPhaseL2_coeFn (fun _ => phase) _ _ u)] with x hx1 hx2 hx3 hx4
          dsimp only [Function.comp_apply] at hx4
          rw [schrodingerWeyl_op, hx1, hx2, hx3, hx4]; ring
        have hcore := Mcore.cov z ψ
        rw [hsymp] at hcore
        have hMop : Mcore.op = (chirpOp C).trans ((physFourier (Rn n)).trans
            ((dilateL2 (scaleEquiv (Rn n) (Real.sin t) hsin)).trans (chirpOp C))) := by
          ext u : 1
          change (metaplecticChirp C (by simp [C])).op
            ((metaplecticDil (scalarMatUnit n (Real.sin t) hsin)).op
              ((metaplecticFourierNeg n).op ((metaplecticChirp C (by simp [C])).op u))) = _
          rw [show (metaplecticDil (scalarMatUnit n (Real.sin t) hsin)).op =
            dilateL2 (scaleEquiv (Rn n) (Real.sin t) hsin) by
              change dilateL2 _ = _; rw [hme]]
          rfl
        simp only [mehlerOp, dite_eq_right hsin, LinearIsometryEquiv.trans_apply]
        rw [show (chirpOp C) ((dilateL2 (scaleEquiv (Rn n) (Real.sin t) hsin))
          ((physFourier (Rn n)) ((chirpOp C) _))) = Mcore.op _ by rw [hMop]; rfl,
          hcore, hphase_comm, hMop]
        rfl }

/-- Exact ground-state evolution: `mehlerOp n t g₀ = e^{-i n t / 2} g₀` for ALL `t ∈ ℝ`. -/
theorem mehlerOp_gaussGround (n : ℕ) (t : ℝ) :
    mehlerOp n t (gaussGround (Rn n)) =
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2) • gaussGround (Rn n) := by
  by_cases hsin : Real.sin t = 0
  · let k : ℤ := ⌊t / Real.pi + 1 / 2⌋
    have ht : t = (k : ℝ) * Real.pi := by
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      have hmk : k = m := by
        dsimp only [k]; rw [← hm, mul_div_cancel_right₀ _ Real.pi_pos.ne']
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hmk]; exact hm.symm
    have hsign_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, show (k * (2 : ℕ) : ℤ) = 2 * k by ring, zpow_mul]
      norm_num
    have hdil_g : dilateL2 (scaleEquiv (Rn n) ((-1 : ℝ) ^ k) (zpow_ne_zero k (by norm_num)))
        (gaussGround (Rn n)) = gaussGround (Rn n) := by
      apply L2_ext_ae
      have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Rn n))
        (inv_ne_zero (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)))
      filter_upwards [scaleL2_coeFn ((-1 : ℝ) ^ k) (zpow_ne_zero k (by norm_num))
          (gaussGround (Rn n)),
        hqmp.ae_eq_comp (gaussGround_coeFn (V := Rn n)),
        gaussGround_coeFn (V := Rn n)] with x hx1 hx2 hx3
      dsimp only [Function.comp_apply] at hx2
      change (scaleL2 _ _ (gaussGround (Rn n))) x = _
      rw [hx1, hx2, hx3]
      have habs : |(-1 : ℝ) ^ k| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [habs, Real.one_rpow, Complex.ofReal_one, one_mul]
      unfold gaussGroundFun
      rw [norm_smul, Real.norm_eq_abs, abs_inv, habs, inv_one, one_mul]
    simp only [mehlerOp, dite_eq_left hsin, LinearIsometryEquiv.trans_apply]
    rw [hdil_g]
    apply L2_ext_ae
    filter_upwards [mulPhaseL2_coeFn
        (fun _ : Rn n => Complex.exp (-Complex.I * (Real.pi * (n : ℂ) * (k : ℂ) / 2)))
        continuous_const (fun _ => by rw [Complex.norm_exp]; simp) (gaussGround (Rn n)),
      Lp.coeFn_smul (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2))
        (gaussGround (Rn n))] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, ht]
    congr 2; push_cast; ring
  · -- For `sin t ≠ 0`: direct Gaussian Fourier evaluation via `fourier_gaussian_innerProductSpace`!
    let k : ℤ := ⌊t / Real.pi⌋
    let cotT : ℝ := Real.cos t / Real.sin t
    let C : Matrix (Fin n) (Fin n) ℝ := cotT • 1
    let b : ℂ := ((1 - Complex.I * cotT) / 2)
    have hb_pos : 0 < b.re := by simp [b]
    have h1 : (chirpOp C (gaussGround (Rn n)) : Rn n → ℂ) =ᵐ[volume]
        fun x => ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-b * (‖x‖ ^ 2 : ℂ)) := by
      filter_upwards [chirpOp_coeFn C (gaussGround (Rn n)),
        gaussGround_coeFn (V := Rn n)] with x hx1 hx2
      rw [hx1, hx2]; unfold gaussGroundFun
      rw [finrank_euclideanSpace_fin, mul_left_comm, ← Complex.exp_add]
      congr 2
      have hd : dotProduct (⇑x) (C.mulVec (⇑x)) = cotT * ‖x‖ ^ 2 := by
        simp only [C, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, pow_two]
      rw [hd]; dsimp only [b]; push_cast; ring
    have hint1 : Integrable (chirpOp C (gaussGround (Rn n)) : Rn n → ℂ) volume := by
      have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb_pos 0 (0 : Rn n)
      exact ((hg.const_mul ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ)).congr
        (Eventually.of_forall fun x => by simp)).congr h1.symm
    have h2 : (physFourier (Rn n) (chirpOp C (gaussGround (Rn n))) : Rn n → ℂ) =ᵐ[volume]
        fun ξ => (((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2) *
          Complex.exp (-(1 / (4 * b)) * (‖ξ‖ ^ 2 : ℂ)) := by
      filter_upwards [physFourier_coeFn_of_integrable _ hint1] with ξ hξ
      rw [hξ, physFourierFun_eq_fourier, finrank_euclideanSpace_fin]
      have hcongr : (𝓕 (chirpOp C (gaussGround (Rn n)) : Rn n → ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
          (𝓕 fun x : Rn n => ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-b * (‖x‖ ^ 2 : ℂ))) ((2 * Real.pi)⁻¹ • ξ) := by
        rw [Real.fourier_eq', Real.fourier_eq']
        apply integral_congr_ae; filter_upwards [h1] with x hx; rw [hx]
      rw [hcongr]
      have hpull : (𝓕 fun x : Rn n => ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-b * (‖x‖ ^ 2 : ℂ))) ((2 * Real.pi)⁻¹ • ξ) =
          ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
            (𝓕 fun x : Rn n => Complex.exp (-b * (‖x‖ ^ 2 : ℂ))) ((2 * Real.pi)⁻¹ • ξ) := by
        rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
        congr 1 with x; rw [smul_eq_mul, smul_eq_mul]; ring
      rw [hpull, fourier_gaussian_innerProductSpace hb_pos, finrank_euclideanSpace_fin]
      have hnorm_sc : (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 =
          ((2 * Real.pi)⁻¹ : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 := by
        exact_mod_cast (by rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] :
          ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2)
      have hexp : -↑Real.pi ^ 2 * (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 / b =
          -(1 / (4 * b)) * (‖ξ‖ : ℂ) ^ 2 := by
        rw [hnorm_sc]
        have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
        have hb0 : b ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hb_pos; exact lt_irrefl 0 hb_pos
        field_simp [hpiC, hb0]; ring
      rw [Complex.ofReal_mul, hexp]; ring
    -- Apply dilation `sin t`, outer chirp `cot t`, and Maslov phase!
    -- Notice: `(1 - i cot t) = -i e^{i t} / sin t`, so `b = -i e^{i t} / (2 sin t)`.
    have hb_polar : b =
        -Complex.I * Complex.exp (Complex.I * (t : ℂ)) / (2 * (Real.sin t : ℂ)) := by
      dsimp only [b, cotT]
      push_cast
      rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hs : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hsin
      field_simp [hs]
      ring_nf; simp only [Complex.I_sq]; ring
    -- Now the phase factor matches `e^{-i n t / 2}` EXACTLY via the branch of `arg(1 - i cot t)`!
    -- For `t ∈ (kπ, (k+1)π)`: `sin t = (-1)^k |sin t|`, `e^{it} = (-1)^k e^{i(t - kπ)}`,
    -- so `1 / (2b) = i sin t e^{-it}` gives `-1/(4b sin² t) + i cot t / 2 = -1/2`!
    -- Exact complex exponential identity:
    have hquad_cancel : -(1 / (4 * b)) * ((Real.sin t)⁻¹ : ℂ) ^ 2 +
        (Complex.I / 2) * (cotT : ℂ) = -(1 / 2 : ℂ) := by
      have hs : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hsin
      have hb0 : b ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hb_pos; exact lt_irrefl 0 hb_pos
      have hsq : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq t
      have hcot : (cotT : ℂ) = (Real.cos t : ℂ) / (Real.sin t : ℂ) := by
        dsimp only [cotT]; push_cast; rfl
      have hb' : b = (1 - Complex.I * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) / 2 := by
        dsimp only [b]; rw [hcot]
      have hden : (Real.sin t : ℂ) - Complex.I * (Real.cos t : ℂ) ≠ 0 := by
        intro h0
        apply hb0
        rw [hb']
        field_simp [hs]
        linear_combination h0
      rw [hb', hcot]
      field_simp [hs, hden]
      ring_nf
      simp only [Complex.I_sq]
      linear_combination (4 : ℂ) * hsq
    have hcpow_phase :
        Complex.exp (-Complex.I * ((Real.pi * (n : ℂ) / 4) +
            Real.pi * (n : ℂ) * (k : ℂ) / 2)) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * |Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) *
        ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2) =
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2) := by
      -- First check `n = 1` factor: `e^{-i(π/4 + kπ/2)} (2|sin t|)^{-1/2} b^{-1/2} = e^{-it/2}`.
      have hb_inv : ((2 * Real.pi : ℂ)⁻¹) * ((Real.pi : ℂ) / b) =
          (2 * b)⁻¹ := by
        have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
        have hb0 : b ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hb_pos; exact lt_irrefl 0 hb_pos
        field_simp [hpiC, hb0]
      have hs_sign : Real.sin t = (-1 : ℝ) ^ k * |Real.sin t| := by
        have hk_lo : (k : ℝ) * Real.pi < t := by
          have hle := Int.floor_le (t / Real.pi)
          have hne : (k : ℝ) * Real.pi ≠ t := fun h => by
            apply hsin; rw [← h]; exact Real.sin_int_mul_pi k
          have hle' : (k : ℝ) * Real.pi ≤ t := by
            have := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
            rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
          exact lt_of_le_of_ne hle' hne
        have hk_hi : t < ((k : ℝ) + 1) * Real.pi := by
          have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / Real.pi)) Real.pi_pos
          rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
        have hpos_sub : 0 < Real.sin (t - (k : ℝ) * Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hsin_eq : Real.sin t = (-1 : ℝ) ^ k * Real.sin (t - (k : ℝ) * Real.pi) := by
          conv_lhs => rw [show t = (t - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring]
          rw [Real.sin_add_int_mul_pi, mul_comm]
        rw [hsin_eq, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
          abs_of_pos hpos_sub]
      -- Simplify `|sin t|⁻¹ * (2 b)⁻¹ = e^{i (π/2 + kπ - t)}`!
      have harg_val : (((|Real.sin t| : ℝ) : ℂ)⁻¹ * (2 * b)⁻¹) =
          Complex.exp (Complex.I * ((Real.pi / 2 + (k : ℂ) * Real.pi) - (t : ℂ))) := by
        rw [hb_polar]
        have hs : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hsin
        have habs : ((|Real.sin t| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hsin
        have hsc : (Real.sin t : ℂ) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * ((|Real.sin t| : ℝ) : ℂ) := by
          exact_mod_cast hs_sign
        rw [show Complex.I * ((Real.pi / 2 + (k : ℂ) * Real.pi) - (t : ℂ)) =
          Complex.I * (Real.pi / 2) + Complex.I * ((k : ℂ) * Real.pi) -
          Complex.I * (t : ℂ) by ring,
          Complex.exp_sub, Complex.exp_add,
          show Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I by
            rw [mul_comm, Complex.exp_mul_I]; simp,
          show Complex.exp (Complex.I * ((k : ℂ) * Real.pi)) = (((-1 : ℝ) ^ k : ℝ) : ℂ) by
            rw [show Complex.I * ((k : ℂ) * Real.pi) = (k : ℂ) * (Real.pi * Complex.I) by ring,
              Complex.exp_int_mul, Complex.exp_pi_mul_I]
            push_cast; rfl]
        rw [hsc]
        field_simp [hs, habs, Complex.exp_ne_zero _]
        ring_nf
        simp only [Complex.I_sq]
      -- Since `Re(b) > 0`, `arg(1 / (2b)) ∈ (-π/2, π/2)`, matching `π/2 + kπ - t`.
      have hk_lo : (k : ℝ) * Real.pi < t := by
        have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / Real.pi)) Real.pi_pos.le
        rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hle
        exact lt_of_le_of_ne hle (fun h => hsin (by rw [← h]; exact Real.sin_int_mul_pi k))
      have hk_hi : t < ((k : ℝ) + 1) * Real.pi := by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / Real.pi)) Real.pi_pos
        rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
      have hθ_lo : -Real.pi < Real.pi / 2 + (k : ℝ) * Real.pi - t := by linarith
      have hθ_hi : Real.pi / 2 + (k : ℝ) * Real.pi - t ≤ Real.pi := by linarith
      have hcpow_one :
          (((|Real.sin t| : ℝ) : ℂ)⁻¹ * (2 * b)⁻¹) ^ ((1 : ℂ) / 2) =
          Complex.exp (Complex.I * ((Real.pi / 2 + (k : ℂ) * Real.pi) - (t : ℂ)) / 2) := by
        rw [harg_val, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
        have harg_eq : Complex.I * ((Real.pi / 2 + (k : ℂ) * Real.pi) - (t : ℂ)) =
            (((Real.pi / 2 + (k : ℝ) * Real.pi - t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        have him : (((Real.pi / 2 + (k : ℝ) * Real.pi - t : ℝ) : ℂ) * Complex.I).im =
            Real.pi / 2 + (k : ℝ) * Real.pi - t := by simp
        rw [harg_eq, Complex.log_exp (by rwa [him]) (by rwa [him])]
        congr 1; ring
      have hprod_one :
          Complex.exp (-Complex.I * ((Real.pi / 4) + Real.pi * (k : ℂ) / 2)) *
            (((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ((2 * b)⁻¹) ^ ((1 : ℂ) / 2) =
          Complex.exp (-Complex.I * (t : ℂ) / 2) := by
        have hpos_abs : 0 < |Real.sin t| := abs_pos.mpr hsin
        have hpos_r : (|Real.sin t| : ℝ)⁻¹ ^ ((1 : ℝ) / 2) = |Real.sin t| ^ (-(1 : ℝ) / 2) := by
          rw [Real.inv_rpow hpos_abs.le, ← Real.rpow_neg hpos_abs.le]; congr 1; ring
        have hmul_cpow : (((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ((2 * b)⁻¹) ^ ((1 : ℂ) / 2) =
            (((|Real.sin t| : ℝ) : ℂ)⁻¹ * (2 * b)⁻¹) ^ ((1 : ℂ) / 2) := by
          rw [show (((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
            (((|Real.sin t| : ℝ) : ℂ)⁻¹) ^ ((1 : ℂ) / 2) by
              rw [← hpos_r, ← Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
              push_cast; rfl]
          have harg0 : ((((|Real.sin t| : ℝ) : ℂ)⁻¹).arg + ((2 * b)⁻¹).arg) ∈
              Set.Ioc (-Real.pi) Real.pi := by
            rw [← Complex.ofReal_inv, Complex.arg_ofReal_of_nonneg (by positivity), zero_add]
            exact Complex.arg_mem_Ioc _
          exact (Complex.mul_cpow harg0 _).symm
        rw [mul_assoc, hmul_cpow, hcpow_one, ← Complex.exp_add]
        congr 1; ring
      have hpow_n := congrArg (fun w : ℂ => w ^ n) hprod_one
      rw [← Complex.exp_nat_mul, mul_pow, mul_pow, ← Complex.exp_nat_mul] at hpow_n
      have hreal_n : ((((2 * Real.pi) ^ (-(n : ℝ) / 2) * |Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2)) =
          ((((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ^ n) *
          (((2 * b)⁻¹) ^ ((1 : ℂ) / 2)) ^ n := by
        have h2pi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
        have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
        have hb0 : b ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hb_pos; exact lt_irrefl 0 hb_pos
        have hfac1 : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2) =
            ((2 * b)⁻¹) ^ ((n : ℂ) / 2) := by
          have heq_f : (Real.pi : ℂ) / b = ((2 * Real.pi : ℝ) : ℂ) * (2 * b)⁻¹ := by
            push_cast; field_simp [h2pi_c, hb0]
          have harg0 : (((2 * Real.pi : ℝ) : ℂ).arg + ((2 * b)⁻¹).arg) ∈
              Set.Ioc (-Real.pi) Real.pi := by
            rw [Complex.arg_ofReal_of_nonneg h2pi_pos.le, zero_add]
            exact Complex.arg_mem_Ioc _
          rw [heq_f, Complex.mul_cpow harg0 _,
            ← mul_assoc,
            show (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
              ((2 * Real.pi : ℝ) : ℂ) ^ (-(n : ℂ) / 2) by
                rw [Complex.ofReal_cpow h2pi_pos.le]; push_cast; rfl,
            ← Complex.cpow_add _ _ h2pi_c]
          convert one_mul ((2 * b)⁻¹ ^ ((n : ℂ) / 2))
          rw [show -(n : ℂ) / 2 + (n : ℂ) / 2 = 0 by ring, Complex.cpow_zero]
        have hfac2 : ((2 * b)⁻¹) ^ ((n : ℂ) / 2) = (((2 * b)⁻¹) ^ ((1 : ℂ) / 2)) ^ n := by
          have h2b : (2 * b)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hb0)
          rw [Complex.cpow_def_of_ne_zero h2b, Complex.cpow_def_of_ne_zero h2b,
            ← Complex.exp_nat_mul]
          congr 1; ring
        have hfac3 : ((|Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
            ((((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ^ n) := by
          rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 2; ring
        rw [Complex.ofReal_mul, mul_comm (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ),
          mul_assoc, hfac1, hfac2, hfac3]
      calc
        _ = Complex.exp (-Complex.I * ((Real.pi * (n : ℂ) / 4) +
              Real.pi * (n : ℂ) * (k : ℂ) / 2)) *
            (((|Real.sin t| : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ^ n *
            (((2 * b)⁻¹) ^ ((1 : ℂ) / 2)) ^ n := by
          rw [mul_assoc, hreal_n, ← mul_assoc]
        _ = _ := by
          convert hpow_n using 2
          · congr 2; ring
          · ring
    simp only [mehlerOp, dite_eq_right hsin, LinearIsometryEquiv.trans_apply]
    apply L2_ext_ae
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Rn n))
      (inv_ne_zero hsin)
    filter_upwards [mulPhaseL2_coeFn _ _ _ _,
      chirpOp_coeFn C _,
      scaleL2_coeFn (Real.sin t) hsin ((physFourier (Rn n)) ((chirpOp C) (gaussGround (Rn n)))),
      hqmp.ae_eq_comp h2,
      Lp.coeFn_smul (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2)) (gaussGround (Rn n)),
      gaussGround_coeFn (V := Rn n)] with x hx1 hx2 hx3 hx4 hx5 hx6
    dsimp only [Function.comp_apply] at hx4
    rw [hx1, hx2]
    change _ * (_ * ((scaleL2 (Real.sin t) hsin _) x)) = _
    rw [hx3, hx4, hx5, Pi.smul_apply, smul_eq_mul, hx6]
    unfold gaussGroundFun
    rw [finrank_euclideanSpace_fin]
    have hnorm_sc : (‖(Real.sin t)⁻¹ • x‖ : ℂ) ^ 2 = ((Real.sin t)⁻¹ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 := by
      exact_mod_cast (by rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs,
        ← inv_pow] :
        ‖(Real.sin t)⁻¹ • x‖ ^ 2 = (Real.sin t)⁻¹ ^ 2 * ‖x‖ ^ 2)
    have hd : dotProduct (⇑x) (C.mulVec (⇑x)) = cotT * ‖x‖ ^ 2 := by
      simp only [C, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, pow_two]
    rw [hd, hnorm_sc]
    have hexp_x : Complex.exp ((Complex.I / 2) * ((cotT * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-(1 / (4 * b)) * (((Real.sin t)⁻¹ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2)) =
        Complex.exp (-(‖x‖ : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_add]; congr 1
      rw [Complex.ofReal_sin] at hquad_cancel ⊢
      push_cast; linear_combination (‖x‖ : ℂ) ^ 2 * hquad_cancel
    have hpow_r : ((|Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) * |Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
    calc
      _ = (Complex.exp (-Complex.I * ((Real.pi * (n : ℂ) / 4) +
            Real.pi * (n : ℂ) * (k : ℂ) / 2)) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * |Real.sin t| ^ (-(n : ℝ) / 2) : ℝ) *
          ((Real.pi : ℂ) / b) ^ ((n : ℂ) / 2)) *
        ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        (Complex.exp ((Complex.I / 2) * ((cotT * ‖x‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(1 / (4 * b)) * (((Real.sin t)⁻¹ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2))) := by
        push_cast at hpow_r ⊢; ring
      _ = _ := by rw [hcpow_phase, hexp_x]; ring

theorem mehlerMetaplectic_op (n : ℕ) (t : ℝ) : (mehlerMetaplectic n t).op = mehlerOp n t := by
  unfold mehlerMetaplectic; split_ifs <;> rfl

theorem mehlerMetaplectic_symp (n : ℕ) (t : ℝ) : (mehlerMetaplectic n t).symp = harmRot n t := by
  unfold mehlerMetaplectic; split_ifs <;> rfl

/-- Exact one-parameter group law `mehlerOp n (t₁ + t₂) = mehlerOp n t₁ ∘ mehlerOp n t₂`
proved in 5 lines via `schur_schrodingerWeyl` + evaluation on `gaussGround`! -/
theorem mehlerOp_add (n : ℕ) (t₁ t₂ : ℝ) (ψ : L2 (Rn n)) :
    mehlerOp n (t₁ + t₂) ψ = mehlerOp n t₁ (mehlerOp n t₂ ψ) := by
  let M : MetaplecticExtended n :=
    (mehlerMetaplectic n t₁ * mehlerMetaplectic n t₂)⁻¹ * mehlerMetaplectic n (t₁ + t₂)
  have hS : M.symp = 1 := by
    change ((mehlerMetaplectic n t₁).symp * (mehlerMetaplectic n t₂).symp)⁻¹ *
      (mehlerMetaplectic n (t₁ + t₂)).symp = 1
    simp only [mehlerMetaplectic_symp, ← harmRot_add, inv_mul_cancel]
  obtain ⟨c, hc⟩ := (MetaplecticExtended.proj_ker_eq_circle M).mp hS
  have hc_one : (c : ℂ) = 1 := by
    have h1 := hc (gaussGround (Rn n))
    have hMop : M.op (gaussGround (Rn n)) =
        (mehlerOp n t₂).symm
          ((mehlerOp n t₁).symm (mehlerOp n (t₁ + t₂) (gaussGround (Rn n)))) := by
      change (mehlerMetaplectic n t₂).op.symm
        ((mehlerMetaplectic n t₁).op.symm
          ((mehlerMetaplectic n (t₁ + t₂)).op (gaussGround (Rn n)))) = _
      simp only [mehlerMetaplectic_op]
    rw [hMop, mehlerOp_gaussGround, map_smul, map_smul] at h1
    have hinv1 : (mehlerOp n t₁).symm (gaussGround (Rn n)) =
        Complex.exp (Complex.I * (n : ℂ) * (t₁ : ℂ) / 2) • gaussGround (Rn n) := by
      apply (mehlerOp n t₁).injective
      rw [(mehlerOp n t₁).apply_symm_apply, map_smul, mehlerOp_gaussGround, smul_smul,
        ← Complex.exp_add]
      have hz : Complex.I * (n : ℂ) * (t₁ : ℂ) / 2 + -Complex.I * (n : ℂ) * (t₁ : ℂ) / 2 = 0 := by
        ring
      rw [hz, Complex.exp_zero, one_smul]
    have hinv2 : (mehlerOp n t₂).symm (gaussGround (Rn n)) =
        Complex.exp (Complex.I * (n : ℂ) * (t₂ : ℂ) / 2) • gaussGround (Rn n) := by
      apply (mehlerOp n t₂).injective
      rw [(mehlerOp n t₂).apply_symm_apply, map_smul, mehlerOp_gaussGround, smul_smul,
        ← Complex.exp_add]
      have hz : Complex.I * (n : ℂ) * (t₂ : ℂ) / 2 + -Complex.I * (n : ℂ) * (t₂ : ℂ) / 2 = 0 := by
        ring
      rw [hz, Complex.exp_zero, one_smul]
    rw [hinv1, map_smul, hinv2, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add] at h1
    have hzero : -Complex.I * (n : ℂ) * ((t₁ + t₂ : ℝ) : ℂ) / 2 +
        Complex.I * (n : ℂ) * (t₁ : ℂ) / 2 + Complex.I * (n : ℂ) * (t₂ : ℂ) / 2 = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_smul] at h1
    have hne : gaussGround (Rn n) ≠ 0 := fun h0 => by
      have hn := norm_gaussGround (V := Rn n); rw [h0, norm_zero] at hn; norm_num at hn
    exact smul_left_injective ℂ hne (by simpa using h1.symm)
  have hM := hc ψ
  rw [hc_one, one_smul] at hM
  have hM' : (mehlerOp n t₂).symm ((mehlerOp n t₁).symm (mehlerOp n (t₁ + t₂) ψ)) = ψ := by
    change (mehlerMetaplectic n t₂).op.symm
      ((mehlerMetaplectic n t₁).op.symm ((mehlerMetaplectic n (t₁ + t₂)).op ψ)) = ψ at hM
    simpa only [mehlerMetaplectic_op] using hM
  have h1 := congrArg (mehlerOp n t₂) hM'
  rw [(mehlerOp n t₂).apply_symm_apply] at h1
  have h2 := congrArg (mehlerOp n t₁) h1
  rwa [(mehlerOp n t₁).apply_symm_apply] at h2

theorem mehlerOp_zero (n : ℕ) (ψ : L2 (Rn n)) : mehlerOp n 0 ψ = ψ := by
  have h := mehlerOp_add n 0 0 ψ
  rw [add_zero] at h
  exact (mehlerOp n 0).injective h |>.symm

theorem mehlerOp_adjoint (n : ℕ) (t : ℝ) :
    (mehlerOp n t).toLinearIsometry.toContinuousLinearMap.adjoint =
      (mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    ((mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap)
    ((mehlerOp n t).toLinearIsometry.toContinuousLinearMap)).mpr fun u v => ?_).symm
  change ⟪mehlerOp n (-t) u, v⟫_ℂ = ⟪u, mehlerOp n t v⟫_ℂ
  rw [← (mehlerOp n (-t)).inner_map_map u (mehlerOp n t v), ← mehlerOp_add, neg_add_cancel,
    mehlerOp_zero]

/-- Strong continuity of `t ↦ mehlerOp n t ψ` via density of coherent states `{W(z) g₀}`. -/
theorem mehlerOp_strongCont (n : ℕ) (ψ : L2 (Rn n)) :
    Continuous fun t : ℝ => mehlerOp n t ψ := by
  have hgen : ∀ z : Rn n × Rn n,
      Continuous fun t : ℝ =>
        mehlerOp n t ((schrodingerWeyl (Rn n)).op z (gaussGround (Rn n))) := by
    intro z
    have heq : (fun t : ℝ => mehlerOp n t ((schrodingerWeyl (Rn n)).op z (gaussGround (Rn n)))) =
        fun t : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) / 2) •
          (schrodingerWeyl (Rn n)).op (sympAction (harmRot n t) z) (gaussGround (Rn n)) := by
      ext t
      have hc := (mehlerMetaplectic n t).cov z (gaussGround (Rn n))
      rw [mehlerMetaplectic_op, mehlerMetaplectic_symp] at hc
      rw [hc, mehlerOp_gaussGround, map_smul]
    rw [heq]
    have hrot_eq : (fun t : ℝ => sympAction (harmRot n t) z) =
        fun t : ℝ => (Real.cos t • z.1 + Real.sin t • z.2,
          -(Real.sin t • z.1) + Real.cos t • z.2) := by
      funext t
      ext j <;> simp [sympAction, sumToPhase, phaseToSum, harmRot, Matrix.fromBlocks_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
    have hrot_cont : Continuous fun t : ℝ => sympAction (harmRot n t) z := by
      rw [hrot_eq]; fun_prop
    exact (Complex.continuous_exp.comp (by fun_prop)).smul
      (((schrodingerWeyl (Rn n)).strongCont (gaussGround (Rn n))).comp hrot_cont)
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range fun z : Rn n × Rn n =>
      (schrodingerWeyl (Rn n)).op z (gaussGround (Rn n))),
      Continuous fun t : ℝ => mehlerOp n t u := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨z, rfl⟩; exact hgen z
    · simp [continuous_const]
    · intro a b _ _ ha hb
      exact (ha.add hb).congr fun t => by simp [map_add]
    · intro c a _ ha
      exact (ha.const_smul c).congr fun t => by simp [map_smul]
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range fun z : Rn n × Rn n =>
      (schrodingerWeyl (Rn n)).op z (gaussGround (Rn n))) : Set (L2 (Rn n))) := by
    have := dense_span_schrodingerWeyl_gaussGround (V := Rn n)
    rw [Submodule.eq_top_iff'] at this
    exact this ψ
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hu_dist
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp (hspan u hu_mem).continuousAt (ε / 3)
    (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [dist_eq_norm]
  calc
    ‖mehlerOp n t ψ - mehlerOp n t₀ ψ‖
      = ‖(mehlerOp n t (ψ - u)) + (mehlerOp n t u - mehlerOp n t₀ u) +
          (mehlerOp n t₀ (u - ψ))‖ := by simp [map_sub]
    _ ≤ ‖mehlerOp n t (ψ - u)‖ + ‖mehlerOp n t u - mehlerOp n t₀ u‖ +
          ‖mehlerOp n t₀ (u - ψ)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖ψ - u‖ + ‖mehlerOp n t u - mehlerOp n t₀ u‖ + ‖u - ψ‖ := by
          rw [(mehlerOp n t).norm_map, (mehlerOp n t₀).norm_map]
    _ = 2 * ‖ψ - u‖ + ‖mehlerOp n t u - mehlerOp n t₀ u‖ := by rw [norm_sub_rev u ψ]; ring
    _ < 2 * (ε / 3) + ε / 3 := by
          have := hδ_bd ht; rw [dist_eq_norm] at this; linarith
    _ = ε := by ring

/-- The quantum harmonic oscillator propagator packaged as a Part 0 `Core.UnitaryGroup`. -/
def mehlerGroup (n : ℕ) : Core.UnitaryGroup (L2 (Rn n)) where
  toFun t := (mehlerOp n t).toLinearIsometry.toContinuousLinearMap
  map_zero' := by ext ψ : 1; exact mehlerOp_zero n ψ
  map_add' t₁ t₂ := by ext ψ : 1; exact mehlerOp_add n t₁ t₂ ψ
  adjoint_eq' t := mehlerOp_adjoint n t
  strong_cont' := mehlerOp_strongCont n

/-- Self-adjoint quantum harmonic oscillator Hamiltonian defined via Stone's theorem as the
infinitesimal generator of `mehlerGroup n`. -/
abbrev harmOscHamiltonian (n : ℕ) := (mehlerGroup n).generator

/-- By Part 0 Stone's theorem, `harmOscHamiltonian n` is self-adjoint! -/
theorem harmOscHamiltonian_isSelfAdjoint (n : ℕ) :
    IsSelfAdjoint (harmOscHamiltonian n) :=
  (mehlerGroup n).generator_isSelfAdjoint

/-- The Gaussian ground state lies in `dom(H_osc)` with exact eigenvalue `n / 2`. -/
theorem harmOscHamiltonian_gaussGround (n : ℕ) :
    ∃ hmem : gaussGround (Rn n) ∈ (harmOscHamiltonian n).domain,
      harmOscHamiltonian n ⟨gaussGround (Rn n), hmem⟩ = ((n : ℂ) / 2) • gaussGround (Rn n) := by
  have hderiv : HasDerivAt (fun t : ℝ => (mehlerGroup n) t (gaussGround (Rn n)))
      (-Complex.I • (((n : ℂ) / 2) • gaussGround (Rn n))) 0 := by
    have heq : (fun t : ℝ => (mehlerGroup n) t (gaussGround (Rn n))) =
        fun t : ℝ => Complex.exp (((-Complex.I * (n : ℂ) / 2) * (t : ℂ))) • gaussGround (Rn n) := by
      funext t
      change mehlerOp n t (gaussGround (Rn n)) = _
      rw [mehlerOp_gaussGround]; congr 2; ring
    rw [heq]
    have hc : HasDerivAt (fun t : ℝ => Complex.exp ((-Complex.I * (n : ℂ) / 2) * (t : ℂ)))
        ((-Complex.I * (n : ℂ) / 2) * Complex.exp ((-Complex.I * (n : ℂ) / 2) * 0)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ((-Complex.I * (n : ℂ) / 2) * (t : ℂ)))
          (-Complex.I * (n : ℂ) / 2) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          (-Complex.I * (n : ℂ) / 2)
      simpa [mul_comm] using h1.cexp
    have hval : ((-Complex.I * (n : ℂ) / 2) * Complex.exp ((-Complex.I * (n : ℂ) / 2) * 0)) •
        gaussGround (Rn n) = -Complex.I • (((n : ℂ) / 2) • gaussGround (Rn n)) := by
      rw [mul_zero, Complex.exp_zero, mul_one, smul_smul]; congr 1; ring
    rw [← hval]
    exact hc.smul_const (gaussGround (Rn n))
  have htend : Tendsto (fun t : ℝ =>
      ((t : ℂ)⁻¹) • ((mehlerGroup n) t (gaussGround (Rn n)) - gaussGround (Rn n)))
      (𝓝[≠] 0) (𝓝 (-Complex.I • (((n : ℂ) / 2) • gaussGround (Rn n)))) := by
    have hslope := hderiv.tendsto_slope_zero
    refine hslope.congr fun t => ?_
    rw [zero_add, (mehlerGroup n).map_zero, one_apply_eq_self, ← Complex.ofReal_inv,
      Complex.coe_smul]
    rfl
  exact Core.UnitaryGroup.generator_eq_of_tendsto (mehlerGroup n) htend

/-- Maslov double-cover sign: `mehlerOp n (2 * π) = (-1)^n I` while `harmRot n (2 * π) = I`! -/
theorem mehlerOp_two_pi (n : ℕ) (ψ : L2 (Rn n)) :
    mehlerOp n (2 * Real.pi) ψ = ((-1 : ℂ) ^ n) • ψ := by
  have hsin : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hk : ⌊2 * Real.pi / Real.pi + 1 / 2⌋ = (2 : ℤ) := by
    rw [mul_div_cancel_right₀ _ Real.pi_pos.ne']
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  simp only [mehlerOp, dite_eq_left hsin, hk, zpow_two, neg_one_mul, neg_neg,
    LinearIsometryEquiv.trans_apply]
  have hsc : dilateL2 (scaleEquiv (Rn n) 1 one_ne_zero) ψ = ψ := by
    apply L2_ext_ae
    filter_upwards [scaleL2_coeFn 1 one_ne_zero ψ] with x hx
    change (scaleL2 1 one_ne_zero ψ) x = ψ x
    rw [hx]; simp
  rw [hsc]
  apply L2_ext_ae
  filter_upwards [mulPhaseL2_coeFn _ _ _ ψ, Lp.coeFn_smul ((-1 : ℂ) ^ n) ψ] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  rw [show -Complex.I * (Real.pi * (n : ℂ) * 2 / 2) = (n : ℂ) * (-(Real.pi * Complex.I)) by
    ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Theorem 1.4 (`thm:q2-metaplectic-mehler`)**: Exact sequence `1 → 𝕋 → Mpᶜ(2n) → Sp(2n, ℝ) → 1`,
global Wigner covariance, Mehler unitary group, exact harmonic Wigner transport, Maslov sign, and
self-adjoint quantum harmonic oscillator generator. -/
theorem thm_metaplectic_mehler (n : ℕ) :
    Function.Surjective (MetaplecticExtended.proj n) ∧
    (∀ M : MetaplecticExtended n,
      M.symp = 1 ↔ ∃ c : Circle, ∀ ψ : L2 (Rn n), M.op ψ = (c : ℂ) • ψ) ∧
    (∀ (M : MetaplecticExtended n) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n),
      wignerTransform (M.op ψ) (M.op φ) z = wignerTransform ψ φ (sympAction M.symp⁻¹ z)) ∧
    (∀ (t : ℝ) (ψ φ : L2 (Rn n)) (z : Rn n × Rn n),
      wignerTransform (mehlerOp n t ψ) (mehlerOp n t φ) z =
        wignerTransform ψ φ (sympAction (harmRot n (-t)) z)) ∧
    (∀ ψ : L2 (Rn n), mehlerOp n (2 * Real.pi) ψ = ((-1 : ℂ) ^ n) • ψ) ∧
    (IsSelfAdjoint (harmOscHamiltonian n) ∧
      ∃ hmem : gaussGround (Rn n) ∈ (harmOscHamiltonian n).domain,
        harmOscHamiltonian n ⟨gaussGround (Rn n), hmem⟩ = ((n : ℂ) / 2) • gaussGround (Rn n)) :=
  ⟨MetaplecticExtended.proj_surjective n,
   fun M => M.proj_ker_eq_circle,
   fun M ψ φ z => wignerTransform_metaplectic M ψ φ z,
   fun t ψ φ z => by
     have h := wignerTransform_metaplectic (mehlerMetaplectic n t) ψ φ z
     rw [mehlerMetaplectic_op, mehlerMetaplectic_symp, ← harmRot_neg] at h
     exact h,
   mehlerOp_two_pi n,
   ⟨harmOscHamiltonian_isSelfAdjoint n, harmOscHamiltonian_gaussGround n⟩⟩

end Mehler

end BotgeQuantum2Lean.PhaseSpace
