/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Semiclassical.StationaryPhase
public import BotgeQuantum2Lean.PhaseSpace.Mehler
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Hamiltonian Flows, Poisson Brackets, and Liouville Transport

Formalizes classical Hamiltonian dynamics on phase space `ℝⁿ × ℝⁿ` and connects it directly
to the Moyal bidifferential term `moyalBidiff n 1` of `StationaryPhase.lean` and the harmonic
oscillator rotation `harmRot n t` of `Mehler.lean`:

* `phaseGrad`, `hamVecField`, `poissonBracket`: Fréchet-gradient phase-space derivative,
  Hamiltonian vector field `X_p = (∇_ξ p, -∇_q p)`, and Poisson bracket
  `{a, p} = ⟨∇_q a, ∇_ξ p⟩ - ⟨∇_ξ a, ∇_q p⟩`.
* `poissonBracket_eq_moyalBidiff`: exact identity
  `({a, p}(z) : ℂ) = moyalBidiff n 1 p a z` for symbols with integrable symplectic Fourier
  transform and first moments.
* `globalFlow`: global flow on `ℝ` for any globally `L`-Lipschitz vector field `X` via
  convergent Picard iteration, with ODE `HasDerivAt`, Grönwall uniqueness, and group law.
* `hamFlow`, `hamFlow_energy_conserved`, `hasDerivAt_comp_hamFlow`: energy conservation and
  Liouville transport `d/dt a(Φ_t(z)) = {a, p}(Φ_t(z))`.
* `hamFlow_harmOsc`: exact identification with `sympAction (harmRot n t)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical

namespace BotgeQuantum2Lean.SpectralAsymptotics

/-! ### Phase-space gradient, Hamiltonian vector field, and Poisson bracket -/

/-- Phase-space gradient `∇p(z) = (∇_q p(z), ∇_ξ p(z))` computed via `fderiv ℝ p z` on the
standard basis of `ℝⁿ × ℝⁿ`. -/
def phaseGrad (n : ℕ) (p : Rn n × Rn n → ℝ) (z : Rn n × Rn n) : Rn n × Rn n :=
  (WithLp.toLp 2 fun j : Fin n => fderiv ℝ p z (EuclideanSpace.single j 1, 0),
   WithLp.toLp 2 fun j : Fin n => fderiv ℝ p z (0, EuclideanSpace.single j 1))

/-- Hamiltonian vector field `X_p(z) = (∇_ξ p(z), -∇_q p(z))`. -/
def hamVecField (n : ℕ) (p : Rn n × Rn n → ℝ) (z : Rn n × Rn n) : Rn n × Rn n :=
  ((phaseGrad n p z).2, -(phaseGrad n p z).1)

/-- Canonical Poisson bracket `{a, p}(z) = ⟨∇_q a, ∇_ξ p⟩ - ⟨∇_ξ a, ∇_q p⟩`. -/
def poissonBracket (n : ℕ) (a p : Rn n × Rn n → ℝ) (z : Rn n × Rn n) : ℝ :=
  ⟪(phaseGrad n a z).1, (phaseGrad n p z).2⟫_ℝ -
    ⟪(phaseGrad n a z).2, (phaseGrad n p z).1⟫_ℝ

private theorem lipschitz_continuous {E : Type*} [NormedAddCommGroup E]
    {X : E → E} {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) :
    Continuous X :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hLip x y).continuous

/-- `phaseGrad` represents the Fréchet derivative: `fderiv ℝ p z v = ⟨∇_q p, v.1⟩ + ⟨∇_ξ p, v.2⟩`.
-/
theorem fderiv_eq_inner_phaseGrad (n : ℕ) (p : Rn n × Rn n → ℝ) (z v : Rn n × Rn n) :
    fderiv ℝ p z v =
      ⟪(phaseGrad n p z).1, v.1⟫_ℝ + ⟪(phaseGrad n p z).2, v.2⟫_ℝ := by
  have hv : v = (∑ j : Fin n, v.1 j • ((EuclideanSpace.single j (1 : ℝ)), (0 : Rn n))) +
      (∑ j : Fin n, v.2 j • ((0 : Rn n), (EuclideanSpace.single j (1 : ℝ)))) := by
    apply Prod.ext
    · ext i; simp [Prod.fst_sum, EuclideanSpace.single, Pi.single_apply]
    · ext i; simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_sum, map_sum]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; simp [phaseGrad]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; simp [phaseGrad]

/-- `poissonBracket n a p z = fderiv ℝ a z (hamVecField n p z)`. -/
theorem poissonBracket_eq_fderiv_hamVecField (n : ℕ) (a p : Rn n × Rn n → ℝ)
    (z : Rn n × Rn n) :
    poissonBracket n a p z = fderiv ℝ a z (hamVecField n p z) := by
  rw [fderiv_eq_inner_phaseGrad, hamVecField, inner_neg_right]
  unfold poissonBracket; ring

/-- The Poisson bracket is skew-symmetric: `{a, p} = -{p, a}`. -/
theorem poissonBracket_skew (n : ℕ) (a p : Rn n × Rn n → ℝ) (z : Rn n × Rn n) :
    poissonBracket n a p z = -poissonBracket n p a z := by
  unfold poissonBracket
  rw [real_inner_comm (phaseGrad n a z).1, real_inner_comm (phaseGrad n a z).2]
  ring

/-- The Poisson bracket of a Hamiltonian with itself vanishes identically: `{p, p} = 0`. -/
theorem poissonBracket_self (n : ℕ) (p : Rn n × Rn n → ℝ) (z : Rn n × Rn n) :
    poissonBracket n p p z = 0 := by
  unfold poissonBracket; rw [real_inner_comm (phaseGrad n p z).2]; ring

/-- `phaseGrad` of a real function given by Fourier synthesis:
`p(z) = Re (c ∫ F(w) e^{i σ(z, w)} dw)`. -/
private def sympFormCLM (n : ℕ) : (Rn n × Rn n) →L[ℝ] (Rn n × Rn n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (u v : Rn n × Rn n) => sympForm u v)
      (fun u₁ u₂ v => sympForm_add_left u₁ u₂ v)
      (fun r u v => sympForm_smul_left r u v)
      (fun u v₁ v₂ => sympForm_add_right u v₁ v₂)
      (fun r u v => sympForm_smul_right r u v))
    2 (fun u v => by
      dsimp only [LinearMap.mk₂_apply]
      calc |sympForm u v| = |⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ| := rfl
        _ ≤ |⟪u.1, v.2⟫_ℝ| + |⟪u.2, v.1⟫_ℝ| := abs_sub _ _
        _ ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ :=
            add_le_add
              (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖u‖ * ‖v‖ := by ring)

private theorem norm_sympForm_le (n : ℕ) (u v : Rn n × Rn n) :
    |sympForm u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  calc |sympForm u v| = |⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ| := rfl
    _ ≤ |⟪u.1, v.2⟫_ℝ| + |⟪u.2, v.1⟫_ℝ| := abs_sub _ _
    _ ≤ ‖u.1‖ * ‖v.2‖ + ‖u.2‖ * ‖v.1‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ :=
        add_le_add
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private theorem sympForm_continuous_right (n : ℕ) (z : Rn n × Rn n) :
    Continuous fun w : Rn n × Rn n => sympForm z w :=
  (sympFormCLM n z).continuous

private theorem abs_coord_fst_le (n : ℕ) (w : Rn n × Rn n) (j : Fin n) : |w.1 j| ≤ ‖w‖ := by
  have h1 : ‖w.1 j‖ ≤ ‖w.1‖ := PiLp.norm_apply_le w.1 j
  have h2 : ‖w.1‖ ≤ ‖w‖ := le_max_left ‖w.1‖ ‖w.2‖
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

private theorem abs_coord_snd_le (n : ℕ) (w : Rn n × Rn n) (j : Fin n) : |w.2 j| ≤ ‖w‖ := by
  have h1 : ‖w.2 j‖ ≤ ‖w.2‖ := PiLp.norm_apply_le w.2 j
  have h2 : ‖w.2‖ ≤ ‖w‖ := le_max_right ‖w.1‖ ‖w.2‖
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

private theorem hasFDerivAt_symp_integral (n : ℕ) (F : Rn n × Rn n → ℂ)
    (hF : Integrable F volume)
    (hF1 : Integrable (fun w : Rn n × Rn n => ‖w‖ * ‖F w‖) volume)
    (z : Rn n × Rn n) :
    HasFDerivAt
      (fun z' : Rn n × Rn n => (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
        ∫ w : Rn n × Rn n, F w * Complex.exp (Complex.I * (sympForm z' w : ℂ)))
      (((((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
        ∫ w : Rn n × Rn n, (F w * Complex.exp (Complex.I * (sympForm z w : ℂ))) •
          (Complex.I • (Complex.ofRealCLM.comp ((sympFormCLM n).flip w))))) z := by
  let L : (Rn n × Rn n) → (Rn n × Rn n) →L[ℝ] ℂ := fun w =>
    Complex.I • (Complex.ofRealCLM.comp ((sympFormCLM n).flip w))
  have hL_norm : ∀ w, ‖L w‖ ≤ 2 * ‖w‖ := fun w => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖Complex.I * (sympForm v w : ℂ)‖ ≤ 2 * ‖w‖ * ‖v‖
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs := norm_sympForm_le n v w
    linarith
  have hpoint : ∀ w (z' : Rn n × Rn n),
      HasFDerivAt (fun x => F w * Complex.exp (Complex.I * (sympForm x w : ℂ)))
        ((F w * Complex.exp (Complex.I * (sympForm z' w : ℂ))) • L w) z' := fun w z' => by
    have hs : HasFDerivAt (fun x => (sympForm x w : ℂ))
        (Complex.ofRealCLM.comp ((sympFormCLM n).flip w)) z' :=
      Complex.ofRealCLM.hasFDerivAt.comp z' ((sympFormCLM n).flip w).hasFDerivAt
    have hmul := (hs.const_mul Complex.I).cexp
    have htot := hmul.const_mul (F w)
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change F w * (Complex.exp (Complex.I * (sympForm z' w : ℂ)) *
        (Complex.I * (sympForm v w : ℂ))) =
      F w * Complex.exp (Complex.I * (sympForm z' w : ℂ)) * (Complex.I * (sympForm v w : ℂ))
    ring
  have hderiv : HasFDerivAt
      (fun z' => ∫ w, F w * Complex.exp (Complex.I * (sympForm z' w : ℂ)))
      (∫ w, (F w * Complex.exp (Complex.I * (sympForm z w : ℂ))) • L w) z := by
    have hF_meas : ∀ z', AEStronglyMeasurable
        (fun w => F w * Complex.exp (Complex.I * (sympForm z' w : ℂ))) volume := fun z' =>
      hF.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_right n z')))).aestronglyMeasurable)
    have hF_int : Integrable
        (fun w => F w * Complex.exp (Complex.I * (sympForm z w : ℂ))) volume :=
      hF.norm.mono' (hF_meas z) (Eventually.of_forall fun w => by
        rw [norm_mul, show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
    have hcL : Continuous L := by
      let T : (Rn n × Rn n) →L[ℝ] ((Rn n × Rn n) →L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          { toFun := L
            map_add' := fun w₁ w₂ => ContinuousLinearMap.ext fun v => by
              change Complex.I * (sympForm v (w₁ + w₂) : ℂ) =
                Complex.I * (sympForm v w₁ : ℂ) + Complex.I * (sympForm v w₂ : ℂ)
              rw [sympForm_add_right, Complex.ofReal_add, mul_add]
            map_smul' := fun r w => ContinuousLinearMap.ext fun v => by
              change Complex.I * (sympForm v (r • w) : ℂ) =
                (r : ℂ) * (Complex.I * (sympForm v w : ℂ))
              rw [sympForm_smul_right, Complex.ofReal_mul]; ring }
          2 (fun w => hL_norm w)
      exact T.continuous
    have hF'_meas : AEStronglyMeasurable
        (fun w => (F w * Complex.exp (Complex.I * (sympForm z w : ℂ))) • L w) volume :=
      (hF_meas z).smul hcL.aestronglyMeasurable
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun w => 2 * (‖w‖ * ‖F w‖))
      (s := Set.univ) Filter.univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall fun w z' _ => ?_) (hF1.const_mul 2)
      (Eventually.of_forall fun w z' _ => hpoint w z')
    rw [norm_smul, norm_mul,
      show Complex.I * (sympForm z' w : ℂ) = (sympForm z' w : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖F w‖ * ‖L w‖ ≤ ‖F w‖ * (2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hL_norm w) (norm_nonneg _)
      _ = 2 * (‖w‖ * ‖F w‖) := by ring
  simpa using hderiv.const_mul (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ)

/-- **Exact Poisson bracket ↔ Moyal bidifferential identity**:
for real-valued symbols `a, p` represented by symplectic Fourier inversion with integrable
first moments, `({a, p}(z) : ℂ) = moyalBidiff n 1 p a z`. -/
theorem poissonBracket_eq_moyalBidiff (n : ℕ) (a p : Rn n × Rn n → ℝ)
    (ha_cont : Continuous a) (ha_int : Integrable (fun z => (a z : ℂ)) volume)
    (hFa_int : Integrable (sympFourier n (fun z => (a z : ℂ))) volume)
    (hFa1 : Integrable (fun w => ‖w‖ * ‖sympFourier n (fun z => (a z : ℂ)) w‖) volume)
    (hp_cont : Continuous p) (hp_int : Integrable (fun z => (p z : ℂ)) volume)
    (hFp_int : Integrable (sympFourier n (fun z => (p z : ℂ))) volume)
    (hFp1 : Integrable (fun w => ‖w‖ * ‖sympFourier n (fun z => (p z : ℂ)) w‖) volume)
    (z : Rn n × Rn n) :
    (poissonBracket n a p z : ℂ) =
      moyalBidiff n 1 (fun w => (p w : ℂ)) (fun w => (a w : ℂ)) z := by
  set Fp := sympFourier n (fun w => (p w : ℂ))
  set Fa := sympFourier n (fun w => (a w : ℂ))
  set c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  have hgrad_formula : ∀ (b : Rn n × Rn n → ℝ) (hb_c : Continuous b)
      (hb_i : Integrable (fun w => (b w : ℂ)) volume)
      (hFb : Integrable (sympFourier n (fun w => (b w : ℂ))) volume)
      (hFb1 : Integrable (fun w => ‖w‖ * ‖sympFourier n (fun w => (b w : ℂ)) w‖) volume)
      (v : Rn n × Rn n),
      (fderiv ℝ b z v : ℂ) = (c : ℂ) * ∫ w, sympFourier n (fun w => (b w : ℂ)) w *
        Complex.exp (Complex.I * (sympForm z w : ℂ)) * (Complex.I * (sympForm v w : ℂ)) := by
    intro b hb_c hb_i hFb hFb1 v
    have hinv : (fun z' => (b z' : ℂ)) = fun z' => (c : ℂ) *
        ∫ w, sympFourier n (fun w => (b w : ℂ)) w *
          Complex.exp (Complex.I * (sympForm z' w : ℂ)) := by
      ext z'; exact sympFourier_inversion n (fun w => (b w : ℂ))
        (Complex.continuous_ofReal.comp hb_c) hb_i hFb z'
    have hD := hasFDerivAt_symp_integral n _ hFb hFb1 z
    rw [← hinv] at hD
    have hDr_diff : DifferentiableAt ℝ b z :=
      (Complex.reCLM.hasFDerivAt.comp z hD).differentiableAt
    have h1 : (fderiv ℝ (fun z' => (b z' : ℂ)) z v) = (fderiv ℝ b z v : ℂ) := by
      have hfd := (Complex.ofRealCLM.hasFDerivAt.comp z hDr_diff.hasFDerivAt).fderiv
      exact congrArg (fun L => L v) hfd
    rw [← h1, hD.fderiv]
    simp only [smul_apply, smul_eq_mul]
    congr 1
    rw [ContinuousLinearMap.integral_apply]
    · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp [smul_eq_mul, mul_assoc, sympFormCLM]
    · let L' : (Rn n × Rn n) →L[ℝ] ((Rn n × Rn n) →L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun w => Complex.I • (Complex.ofRealCLM.comp ((sympFormCLM n).flip w))
            map_add' := fun w₁ w₂ => ContinuousLinearMap.ext fun u => by
              change Complex.I * (sympForm u (w₁ + w₂) : ℂ) =
                Complex.I * (sympForm u w₁ : ℂ) + Complex.I * (sympForm u w₂ : ℂ)
              rw [sympForm_add_right, Complex.ofReal_add, mul_add]
            map_smul' := fun r w => ContinuousLinearMap.ext fun u => by
              change Complex.I * (sympForm u (r • w) : ℂ) =
                (r : ℂ) * (Complex.I * (sympForm u w : ℂ))
              rw [sympForm_smul_right, Complex.ofReal_mul]; ring }
          2 (fun w => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
              norm_smul, Complex.norm_I, one_mul, Complex.ofRealCLM_apply, Complex.norm_real]
            calc |sympForm u w| = |⟪u.1, w.2⟫_ℝ - ⟪u.2, w.1⟫_ℝ| := rfl
              _ ≤ |⟪u.1, w.2⟫_ℝ| + |⟪u.2, w.1⟫_ℝ| := abs_sub _ _
              _ ≤ ‖u.1‖ * ‖w.2‖ + ‖u.2‖ * ‖w.1‖ :=
                  add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              _ ≤ ‖u‖ * ‖w‖ + ‖u‖ * ‖w‖ :=
                  add_le_add
                    (mul_le_mul (le_max_left _ _) (le_max_right _ _)
                      (norm_nonneg _) (norm_nonneg _))
                    (mul_le_mul (le_max_right _ _) (le_max_left _ _)
                      (norm_nonneg _) (norm_nonneg _))
              _ = 2 * ‖w‖ * ‖u‖ := by ring)
      refine (hFb1.const_mul 2).mono' ?_ (Eventually.of_forall fun w => ?_)
      · exact (hFb.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (sympForm_continuous_right n z)))).aestronglyMeasurable)).smul
          L'.continuous.aestronglyMeasurable
      · rw [norm_smul, norm_mul,
          show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        calc ‖sympFourier n (fun w => (b w : ℂ)) w‖ * ‖L' w‖
            ≤ ‖sympFourier n (fun w => (b w : ℂ)) w‖ * (2 * ‖w‖) :=
              mul_le_mul_of_nonneg_left
                ((L'.le_opNorm w).trans (mul_le_mul_of_nonneg_right
                  (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg _)))
                (norm_nonneg _)
          _ = 2 * (‖w‖ * ‖sympFourier n (fun w => (b w : ℂ)) w‖) := by ring
  -- Expand Poisson bracket using phaseGrad = fderiv on single basis vectors
  have hcoord : ∀ j : Fin n,
      (((phaseGrad n a z).1 j * (phaseGrad n p z).2 j -
        (phaseGrad n a z).2 j * (phaseGrad n p z).1 j : ℝ) : ℂ) =
      (c : ℂ) * (c : ℂ) * ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
        Fp q.1 * Fa q.2 *
          ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) := fun j => by
    have hq_a := hgrad_formula a ha_cont ha_int hFa_int hFa1 (EuclideanSpace.single j 1, 0)
    have hp_a := hgrad_formula a ha_cont ha_int hFa_int hFa1 (0, EuclideanSpace.single j 1)
    have hq_p := hgrad_formula p hp_cont hp_int hFp_int hFp1 (EuclideanSpace.single j 1, 0)
    have hp_p := hgrad_formula p hp_cont hp_int hFp_int hFp1 (0, EuclideanSpace.single j 1)
    have hs1 : ∀ w : Rn n × Rn n, sympForm (EuclideanSpace.single j 1, 0) w = w.2 j := fun w => by
      simp [sympForm, EuclideanSpace.inner_single_left]
    have hs2 : ∀ w : Rn n × Rn n, sympForm (0, EuclideanSpace.single j 1) w = -(w.1 j) := fun w =>
      by simp [sympForm, EuclideanSpace.inner_single_left]
    simp_rw [hs1] at hq_a hq_p
    simp_rw [hs2] at hp_a hp_p
    have h1 : Integrable (fun w => Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
        (Complex.I * (w.2 j : ℂ))) volume :=
      hFp1.mono' (hFp_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_right n z)))).aestronglyMeasurable)
        |>.mul (continuous_const.mul (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_snd))).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_coord_snd_le n w j) (norm_nonneg _))
    have h2 : Integrable (fun w => Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
        (Complex.I * (-(w.1 j : ℂ)))) volume :=
      hFa1.mono' (hFa_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_right n z)))).aestronglyMeasurable)
        |>.mul (continuous_const.mul ((Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
            continuous_fst)).neg)).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real,
            show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_coord_fst_le n w j) (norm_nonneg _))
    have h3 : Integrable (fun w => Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
        (Complex.I * (-(w.1 j : ℂ)))) volume :=
      hFp1.mono' (hFp_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_right n z)))).aestronglyMeasurable)
        |>.mul (continuous_const.mul ((Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
            continuous_fst)).neg)).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real,
            show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_coord_fst_le n w j) (norm_nonneg _))
    have h4 : Integrable (fun w => Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
        (Complex.I * (w.2 j : ℂ))) volume :=
      hFa1.mono' (hFa_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_right n z)))).aestronglyMeasurable)
        |>.mul (continuous_const.mul (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_snd))).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            show Complex.I * (sympForm z w : ℂ) = (sympForm z w : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_coord_snd_le n w j) (norm_nonneg _))
    push_cast
    change (fderiv ℝ a z (EuclideanSpace.single j 1, 0) : ℂ) *
        (fderiv ℝ p z (0, EuclideanSpace.single j 1) : ℂ) -
      (fderiv ℝ a z (0, EuclideanSpace.single j 1) : ℂ) *
        (fderiv ℝ p z (EuclideanSpace.single j 1, 0) : ℂ) = _
    rw [hq_a, hp_p, hp_a, hq_p]
    have hm1 : (∫ ξ, Fp ξ * Complex.exp (Complex.I * (sympForm z ξ : ℂ)) *
          (Complex.I * (-(ξ.1 j : ℂ)))) *
        (∫ η, Fa η * Complex.exp (Complex.I * (sympForm z η : ℂ)) *
          (Complex.I * (η.2 j : ℂ))) =
        ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
          Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) := by
      rw [← MeasureTheory.integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [sympForm_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
      push_cast; linear_combination
        -(Fp q.1 * Fa q.2 * (q.1.1 j : ℂ) * (q.2.2 j : ℂ) *
          Complex.exp (Complex.I * (sympForm z q.1 : ℂ)) *
          Complex.exp (Complex.I * (sympForm z q.2 : ℂ))) * hI
    have hm2 : (∫ ξ, Fp ξ * Complex.exp (Complex.I * (sympForm z ξ : ℂ)) *
          (Complex.I * (ξ.2 j : ℂ))) *
        (∫ η, Fa η * Complex.exp (Complex.I * (sympForm z η : ℂ)) *
          (Complex.I * (-(η.1 j : ℂ)))) =
        ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
          Fp q.1 * Fa q.2 * ((q.1.2 j * q.2.1 j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) := by
      rw [← MeasureTheory.integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [sympForm_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
      push_cast; linear_combination
        -(Fp q.1 * Fa q.2 * (q.1.2 j : ℂ) * (q.2.1 j : ℂ) *
          Complex.exp (Complex.I * (sympForm z q.1 : ℂ)) *
          Complex.exp (Complex.I * (sympForm z q.2 : ℂ))) * hI
    have hiA : Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
        Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) volume :=
      (hFp1.mul_prod hFa1).mono'
        ((hFp_int.aestronglyMeasurable.comp_fst.mul hFa_int.aestronglyMeasurable.comp_snd).mul
          (Complex.continuous_ofReal.comp
            (((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
              (continuous_fst.comp continuous_fst)).mul
              ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
                (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
          |>.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((sympForm_continuous_right n z).comp
              (continuous_fst.add continuous_snd))))).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_mul,
            show Complex.I * (sympForm z (q.1 + q.2) : ℂ) =
              (sympForm z (q.1 + q.2) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have h1' : |q.1.1 j| ≤ ‖q.1‖ := abs_coord_fst_le n q.1 j
          have h2' : |q.2.2 j| ≤ ‖q.2‖ := abs_coord_snd_le n q.2 j
          calc ‖Fp q.1‖ * ‖Fa q.2‖ * (|q.1.1 j| * |q.2.2 j|)
              = (|q.1.1 j| * ‖Fp q.1‖) * (|q.2.2 j| * ‖Fa q.2‖) := by ring
            _ ≤ (‖q.1‖ * ‖Fp q.1‖) * (‖q.2‖ * ‖Fa q.2‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1' (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right h2' (norm_nonneg _)) (by positivity) (by positivity))
    have hiB : Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
        Fp q.1 * Fa q.2 * ((q.1.2 j * q.2.1 j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) volume :=
      (hFp1.mul_prod hFa1).mono'
        ((hFp_int.aestronglyMeasurable.comp_fst.mul hFa_int.aestronglyMeasurable.comp_snd).mul
          (Complex.continuous_ofReal.comp
            (((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
              (continuous_snd.comp continuous_fst)).mul
              ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
                (continuous_fst.comp continuous_snd)))).aestronglyMeasurable
          |>.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((sympForm_continuous_right n z).comp
              (continuous_fst.add continuous_snd))))).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_mul,
            show Complex.I * (sympForm z (q.1 + q.2) : ℂ) =
              (sympForm z (q.1 + q.2) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have h1' : |q.1.2 j| ≤ ‖q.1‖ := abs_coord_snd_le n q.1 j
          have h2' : |q.2.1 j| ≤ ‖q.2‖ := abs_coord_fst_le n q.2 j
          calc ‖Fp q.1‖ * ‖Fa q.2‖ * (|q.1.2 j| * |q.2.1 j|)
              = (|q.1.2 j| * ‖Fp q.1‖) * (|q.2.1 j| * ‖Fa q.2‖) := by ring
            _ ≤ (‖q.1‖ * ‖Fp q.1‖) * (‖q.2‖ * ‖Fa q.2‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1' (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right h2' (norm_nonneg _)) (by positivity) (by positivity))
    have hA_eq :
        (c : ℂ) * (∫ w, Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (w.2 j : ℂ))) *
          ((c : ℂ) * (∫ w, Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (-(w.1 j : ℂ))))) =
        (c : ℂ) * (c : ℂ) *
          ((∫ ξ, Fp ξ * Complex.exp (Complex.I * (sympForm z ξ : ℂ)) *
              (Complex.I * (-(ξ.1 j : ℂ)))) *
            (∫ η, Fa η * Complex.exp (Complex.I * (sympForm z η : ℂ)) *
              (Complex.I * (η.2 j : ℂ)))) := by
      ring
    have hB_eq :
        (c : ℂ) * (∫ w, Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (-(w.1 j : ℂ)))) *
          ((c : ℂ) * (∫ w, Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (w.2 j : ℂ)))) =
        (c : ℂ) * (c : ℂ) *
          ((∫ ξ, Fp ξ * Complex.exp (Complex.I * (sympForm z ξ : ℂ)) *
              (Complex.I * (ξ.2 j : ℂ))) *
            (∫ η, Fa η * Complex.exp (Complex.I * (sympForm z η : ℂ)) *
              (Complex.I * (-(η.1 j : ℂ))))) := by
      ring
    have hsub_eq :
        (c : ℂ) * (∫ w, Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (w.2 j : ℂ))) *
          ((c : ℂ) * (∫ w, Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (-(w.1 j : ℂ))))) -
        (c : ℂ) * (∫ w, Fa w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (-(w.1 j : ℂ)))) *
          ((c : ℂ) * (∫ w, Fp w * Complex.exp (Complex.I * (sympForm z w : ℂ)) *
            (Complex.I * (w.2 j : ℂ)))) =
        (c : ℂ) * (c : ℂ) *
          ((∫ q : (Rn n × Rn n) × (Rn n × Rn n),
              Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j : ℝ) : ℂ) *
                Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) -
            (∫ q : (Rn n × Rn n) × (Rn n × Rn n),
              Fp q.1 * Fa q.2 * ((q.1.2 j * q.2.1 j : ℝ) : ℂ) *
                Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)))) := by
      rw [hA_eq, hB_eq, ← mul_sub, hm1, hm2]
    simpa only [Fa, Fp, Complex.ofReal_neg] using
      hsub_eq.trans (by rw [← integral_sub hiA hiB]; congr 1; congr 1 with q; push_cast; ring)
  have hsum : (poissonBracket n a p z : ℂ) =
      (c : ℂ) * (c : ℂ) * ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
        Fp q.1 * Fa q.2 * (sympForm q.1 q.2 : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) := by
    have hpb : poissonBracket n a p z = ∑ j : Fin n,
        ((phaseGrad n a z).1 j * (phaseGrad n p z).2 j -
          (phaseGrad n a z).2 j * (phaseGrad n p z).1 j) := by
      unfold poissonBracket
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [hpb, Complex.ofReal_sum]
    simp_rw [hcoord, ← Finset.mul_sum]
    congr 1
    have hi : ∀ j : Fin n, Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
        Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) volume := fun j =>
      ((hFp1.mul_prod hFa1).const_mul 2).mono'
        ((hFp_int.aestronglyMeasurable.comp_fst.mul hFa_int.aestronglyMeasurable.comp_snd).mul
          (Complex.continuous_ofReal.comp
            ((((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
              (continuous_fst.comp continuous_fst)).mul
              ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
                (continuous_snd.comp continuous_snd))).sub
              (((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
                (continuous_snd.comp continuous_fst)).mul
                ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
                  (continuous_fst.comp continuous_snd))))).aestronglyMeasurable
          |>.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((sympForm_continuous_right n z).comp
              (continuous_fst.add continuous_snd))))).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            show Complex.I * (sympForm z (q.1 + q.2) : ℂ) =
              (sympForm z (q.1 + q.2) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have h1' : |q.1.1 j| ≤ ‖q.1‖ := abs_coord_fst_le n q.1 j
          have h2' : |q.2.2 j| ≤ ‖q.2‖ := abs_coord_snd_le n q.2 j
          have h3' : |q.1.2 j| ≤ ‖q.1‖ := abs_coord_snd_le n q.1 j
          have h4' : |q.2.1 j| ≤ ‖q.2‖ := abs_coord_fst_le n q.2 j
          have habs : |q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j| ≤ 2 * (‖q.1‖ * ‖q.2‖) := by
            calc |q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j|
                ≤ |q.1.1 j| * |q.2.2 j| + |q.1.2 j| * |q.2.1 j| := by
                  simpa [abs_mul] using abs_sub (q.1.1 j * q.2.2 j) (q.1.2 j * q.2.1 j)
              _ ≤ ‖q.1‖ * ‖q.2‖ + ‖q.1‖ * ‖q.2‖ :=
                  add_le_add (mul_le_mul h1' h2' (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul h3' h4' (abs_nonneg _) (norm_nonneg _))
              _ = 2 * (‖q.1‖ * ‖q.2‖) := by ring
          calc ‖Fp q.1‖ * ‖Fa q.2‖ * |q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j|
              ≤ ‖Fp q.1‖ * ‖Fa q.2‖ * (2 * (‖q.1‖ * ‖q.2‖)) :=
                mul_le_mul_of_nonneg_left habs (by positivity)
            _ = 2 * ((‖q.1‖ * ‖Fp q.1‖) * (‖q.2‖ * ‖Fa q.2‖)) := by ring)
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) => ∑ j ∈ s,
            Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) volume ∧
        ∑ j ∈ s, ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
            Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) =
          ∫ q : (Rn n × Rn n) × (Rn n × Rn n), ∑ j ∈ s,
            Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        let g : Fin n → (Rn n × Rn n) × (Rn n × Rn n) → ℂ := fun j q =>
          Fp q.1 * Fa q.2 * ((q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))
        refine ⟨((hi a).add ih.1).congr (Eventually.of_forall fun q => by
            dsimp only [Pi.add_apply]; exact (Finset.sum_insert (f := fun j => g j q) ha).symm), ?_⟩
        rw [Finset.sum_insert ha, ih.2, ← integral_add (hi a) ih.1]
        congr 1 with q; exact (Finset.sum_insert (f := fun j => g j q) ha).symm
    rw [(hsum_int Finset.univ).2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    have hsf : sympForm q.1 q.2 = ∑ j : Fin n, (q.1.1 j * q.2.2 j - q.1.2 j * q.2.1 j) := by
      unfold sympForm
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [hsf, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hsum]; unfold moyalBidiff moyalConvDeriv
  simp only [pow_one]
  -- Shear change of variables (ξ, η) ↦ (ξ, ξ + η)
  have hshear : ∫ q : (Rn n × Rn n) × (Rn n × Rn n),
        Fp q.1 * Fa q.2 * (sympForm q.1 q.2 : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ)) =
      ∫ w : Rn n × Rn n, (∫ ξ : Rn n × Rn n, Fp ξ * Fa (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) *
        Complex.exp (Complex.I * (sympForm z w : ℂ)) := by
    have hsymp_cont : Continuous (fun q : (Rn n × Rn n) × (Rn n × Rn n) => sympForm q.1 q.2) :=
      (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))).sub
        (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))
    have hprod_int : Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
        Fp q.1 * Fa q.2 * (sympForm q.1 q.2 : ℂ) *
          Complex.exp (Complex.I * (sympForm z (q.1 + q.2) : ℂ))) (volume.prod volume) :=
      ((hFp1.mul_prod hFa1).const_mul 2).mono'
        ((hFp_int.aestronglyMeasurable.comp_fst.mul hFa_int.aestronglyMeasurable.comp_snd).mul
          (Complex.continuous_ofReal.comp hsymp_cont).aestronglyMeasurable
          |>.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((sympForm_continuous_right n z).comp
              (continuous_fst.add continuous_snd))))).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          show Complex.I * (sympForm z (q.1 + q.2) : ℂ) =
            (sympForm z (q.1 + q.2) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hs : |sympForm q.1 q.2| ≤ 2 * ‖q.1‖ * ‖q.2‖ := by
          calc |sympForm q.1 q.2| = |⟪q.1.1, q.2.2⟫_ℝ - ⟪q.1.2, q.2.1⟫_ℝ| := rfl
            _ ≤ |⟪q.1.1, q.2.2⟫_ℝ| + |⟪q.1.2, q.2.1⟫_ℝ| := abs_sub _ _
            _ ≤ ‖q.1.1‖ * ‖q.2.2‖ + ‖q.1.2‖ * ‖q.2.1‖ :=
                add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            _ ≤ ‖q.1‖ * ‖q.2‖ + ‖q.1‖ * ‖q.2‖ :=
                add_le_add
                  (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
                  (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
            _ = 2 * ‖q.1‖ * ‖q.2‖ := by ring
        calc ‖Fp q.1‖ * ‖Fa q.2‖ * |sympForm q.1 q.2|
            ≤ ‖Fp q.1‖ * ‖Fa q.2‖ * (2 * ‖q.1‖ * ‖q.2‖) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = 2 * ((‖q.1‖ * ‖Fp q.1‖) * (‖q.2‖ * ‖Fa q.2‖)) := by ring)
    change ∫ q : (Rn n × Rn n) × (Rn n × Rn n), _ ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod _ hprod_int]
    have hmp_sub : ∀ ξ : Rn n × Rn n,
        MeasurePreserving (MeasurableEquiv.subRight ξ)
          (volume : Measure (Rn n × Rn n)) volume := fun ξ =>
      have h1 : MeasurePreserving (fun x : Rn n => x - ξ.1) volume volume :=
        measurePreserving_sub_right volume ξ.1
      have h2 : MeasurePreserving (fun x : Rn n => x - ξ.2) volume volume :=
        measurePreserving_sub_right volume ξ.2
      h1.prod h2
    have hinner_sh : ∀ ξ : Rn n × Rn n,
        ∫ η : Rn n × Rn n, Fp ξ * Fa η * (sympForm ξ η : ℂ) *
            Complex.exp (Complex.I * (sympForm z (ξ + η) : ℂ)) =
          ∫ w : Rn n × Rn n, Fp ξ * Fa (w - ξ) * (sympForm ξ (w - ξ) : ℂ) *
            Complex.exp (Complex.I * (sympForm z w : ℂ)) := fun ξ => by
      have := (hmp_sub ξ).integral_comp'
        (g := fun η : Rn n × Rn n => Fp ξ * Fa η * (sympForm ξ η : ℂ) *
          Complex.exp (Complex.I * (sympForm z (ξ + η) : ℂ)))
      refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
      change Fp ξ * Fa (w - ξ) * (sympForm ξ (w - ξ) : ℂ) *
          Complex.exp (Complex.I * (sympForm z (ξ + (w - ξ)) : ℂ)) = _
      rw [add_sub_cancel]
    simp_rw [hinner_sh]
    have hswap : Integrable (fun q : (Rn n × Rn n) × (Rn n × Rn n) =>
        Fp q.1 * Fa (q.2 - q.1) * (sympForm q.1 (q.2 - q.1) : ℂ) *
          Complex.exp (Complex.I * (sympForm z q.2 : ℂ))) (volume.prod volume) := by
      let φ : (Rn n × Rn n) × (Rn n × Rn n) → (Rn n × Rn n) × (Rn n × Rn n) :=
        fun q => (q.1, q.2 - q.1)
      have hφ_meas : Measurable φ := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      have hmp : MeasurePreserving φ (volume.prod volume) (volume.prod volume) := by
        refine ⟨hφ_meas, Measure.ext fun s hs => ?_⟩
        rw [Measure.map_apply hφ_meas hs]
        have hm : Measurable (Set.indicator s
            (1 : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞)) := measurable_const.indicator hs
        rw [← lintegral_indicator_one (hs.preimage hφ_meas)]
        change ∫⁻ q, (Set.indicator s (1 : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞) ∘ φ) q
            ∂(volume.prod volume) = _
        rw [MeasureTheory.lintegral_prod _ (hm.comp hφ_meas).aemeasurable]
        have hc : ∀ ξ : Rn n × Rn n, ∫⁻ w : Rn n × Rn n,
            (Set.indicator s (1 : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞) ∘ φ) (ξ, w) =
            ∫⁻ η : Rn n × Rn n,
              Set.indicator s (1 : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞) (ξ, η) := fun ξ =>
          (hmp_sub ξ).lintegral_comp'
            (f := fun η => Set.indicator s (1 : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞) (ξ, η))
            (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        rw [lintegral_congr hc, ← MeasureTheory.lintegral_prod _ hm.aemeasurable,
          lintegral_indicator_one hs]
      exact (hmp.integrable_comp_of_integrable hprod_int).congr
        (Eventually.of_forall fun q => by simp [φ, add_sub_cancel])
    rw [MeasureTheory.integral_integral_swap hswap]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_mul_const]
  rw [hshear]
  have hpull : ∫ w : Rn n × Rn n, (c : ℂ) *
        (∫ ξ, Fp ξ * Fa (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) *
        Complex.exp (Complex.I * (sympForm z w : ℂ)) =
      (c : ℂ) * ∫ w : Rn n × Rn n,
        (∫ ξ, Fp ξ * Fa (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) *
        Complex.exp (Complex.I * (sympForm z w : ℂ)) := by
    rw [← integral_const_mul]; congr 1 with w; ring
  rw [hpull]; ring

/-! ### Global flows via Picard iteration and Liouville transport -/

/-- Picard iterates for the ODE `γ' = X(γ)`, `γ(0) = z`. -/
def picard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : E → E) (z : E) : ℕ → ℝ → E
  | 0, _ => z
  | k + 1, t => z + ∫ s in (0 : ℝ)..t, X (picard X z k s)

private theorem picard_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} (hXc : Continuous X) (z : E) :
    ∀ k : ℕ, Continuous (picard X z k)
  | 0 => continuous_const
  | k + 1 =>
      continuous_const.add
        (intervalIntegral.continuous_primitive
          (fun a b => (hXc.comp (picard_continuous hXc z k)).intervalIntegrable a b) 0)

private theorem picard_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) :
    ∀ (k : ℕ) (t : ℝ),
      ‖picard X z (k + 1) t - picard X z k t‖ ≤
        ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  | 0, t => by
      simp only [picard, add_sub_cancel_left, pow_zero, mul_one,
        intervalIntegral.integral_const, sub_zero, norm_smul, Real.norm_eq_abs]
      norm_num; rw [mul_comm]
  | k + 1, t => by
      have hXc : Continuous X := lipschitz_continuous hL hLip
      have hdiff : picard X z (k + 2) t - picard X z (k + 1) t =
          ∫ s in (0 : ℝ)..t, (X (picard X z (k + 1) s) - X (picard X z k s)) := by
        simp only [picard, add_sub_add_left_eq_sub]
        have hi1 : IntervalIntegrable (fun s => X (picard X z (k + 1) s)) volume 0 t :=
          (hXc.comp (picard_continuous hXc z (k + 1))).intervalIntegrable 0 t
        have hi2 : IntervalIntegrable (fun s => X (picard X z k s)) volume 0 t :=
          (hXc.comp (picard_continuous hXc z k)).intervalIntegrable 0 t
        exact (intervalIntegral.integral_sub hi1 hi2).symm
      rw [hdiff]
      have hbd : ∀ s : ℝ, ‖X (picard X z (k + 1) s) - X (picard X z k s)‖ ≤
          (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * |s| ^ (k + 1) := fun s => by
        calc ‖X (picard X z (k + 1) s) - X (picard X z k s)‖
            ≤ L * ‖picard X z (k + 1) s - picard X z k s‖ := hLip _ _
          _ ≤ L * (‖X z‖ * L ^ k * |s| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left (picard_diff_le hL hLip z k s) hL
          _ = (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * |s| ^ (k + 1) := by
              rw [pow_succ]; ring
      have hint_abs : ∫ s in (0 : ℝ)..|t|, s ^ (k + 1) =
          |t| ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
        rw [_root_.integral_pow, zero_pow (by omega), sub_zero]
        congr 1; push_cast; ring
      have hnorm_int : ‖∫ s in (0 : ℝ)..t, (X (picard X z (k + 1) s) - X (picard X z k s))‖ ≤
          (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
            (|t| ^ (k + 2) / ((k + 2 : ℕ) : ℝ)) := by
        rw [← hint_abs, ← intervalIntegral.integral_const_mul]
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]
          calc ‖∫ s in (0 : ℝ)..t, (X (picard X z (k + 1) s) - X (picard X z k s))‖
              ≤ ∫ s in (0 : ℝ)..t, ‖X (picard X z (k + 1) s) - X (picard X z k s)‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht
            _ ≤ ∫ s in (0 : ℝ)..t,
                  (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * s ^ (k + 1) :=
                intervalIntegral.integral_mono_on ht
                  (((hXc.comp (picard_continuous hXc z (k + 1))).sub
                    (hXc.comp (picard_continuous hXc z k))).norm.intervalIntegrable 0 t)
                  ((continuous_pow (k + 1)).intervalIntegrable 0 t |>.const_mul _)
                  fun s hs => by simpa [abs_of_nonneg hs.1] using hbd s
        · push Not at ht
          rw [intervalIntegral.integral_symm, norm_neg, abs_of_neg ht]
          calc ‖∫ s in t..(0 : ℝ), (X (picard X z (k + 1) s) - X (picard X z k s))‖
              ≤ ∫ s in t..(0 : ℝ), ‖X (picard X z (k + 1) s) - X (picard X z k s)‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht.le
            _ ≤ ∫ s in t..(0 : ℝ),
                  (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * (-s) ^ (k + 1) :=
                intervalIntegral.integral_mono_on ht.le
                  (((hXc.comp (picard_continuous hXc z (k + 1))).sub
                    (hXc.comp (picard_continuous hXc z k))).norm.intervalIntegrable t 0)
                  (((continuous_neg.pow (k + 1)).intervalIntegrable t 0).const_mul _)
                  fun s hs => by simpa [abs_of_nonpos hs.2] using hbd s
            _ = ∫ s in (0 : ℝ)..(-t),
                  (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * s ^ (k + 1) := by
                have := intervalIntegral.integral_comp_neg
                  (fun s : ℝ => (‖X z‖ * L ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * s ^ (k + 1))
                  (a := t) (b := 0)
                simpa using this
      refine hnorm_int.trans_eq ?_
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]; ring

/-- Global flow of a globally `L`-Lipschitz vector field `X`, constructed as the uniform-on-compacts
limit of the Picard iterates. -/
def globalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : E → E) (z : E) (t : ℝ) : E :=
  z + ∑' k : ℕ, (picard X z (k + 1) t - picard X z k t)

/-- At `t = 0`, `globalFlow X z 0 = z`. -/
theorem globalFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : E → E) (z : E) : globalFlow X z 0 = z := by
  have hp0 : ∀ k, picard X z k 0 = z := by
    intro k; cases k <;> simp [picard]
  simp [globalFlow, hp0]

private theorem picard_tendsto_globalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) (t : ℝ) :
    Tendsto (fun k => picard X z k t) atTop (𝓝 (globalFlow X z t)) := by
  have hsum : Summable fun k : ℕ => picard X z (k + 1) t - picard X z k t := by
    refine Summable.of_norm_bounded (g := fun k : ℕ =>
        ‖X z‖ * |t| * ((L * |t|) ^ k / (Nat.factorial k : ℝ)))
      ((Real.summable_pow_div_factorial (L * |t|)).mul_left (‖X z‖ * |t|)) fun k => ?_
    refine (picard_diff_le hL hLip z k t).trans ?_
    have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    calc ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        ≤ ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfac
      _ = ‖X z‖ * |t| * ((L * |t|) ^ k / (Nat.factorial k : ℝ)) := by
          rw [mul_pow, pow_succ]; ring
  have ht := hsum.hasSum.tendsto_sum_nat
  have htel : ∀ k, z + ∑ i ∈ Finset.range k, (picard X z (i + 1) t - picard X z i t) =
      picard X z k t := fun k => by
    rw [Finset.sum_range_sub (fun i => picard X z i t) k]; simp [picard]
  exact (ht.const_add z).congr htel

/-- `globalFlow X z` is continuous on `ℝ`. -/
theorem globalFlow_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) :
    Continuous (globalFlow X z) := by
  have hXc : Continuous X := lipschitz_continuous hL hLip
  rw [continuous_iff_continuousAt]; intro t₀
  set R : ℝ := |t₀| + 1
  have hcont_on : ContinuousOn (globalFlow X z) (Set.Icc (-R) R) := by
    have hunif := tendstoUniformlyOn_tsum_nat
      (f := fun k t => picard X z (k + 1) t - picard X z k t)
      (u := fun k => ‖X z‖ * R * ((L * R) ^ k / (Nat.factorial k : ℝ)))
      (s := Set.Icc (-R) R)
      ((Real.summable_pow_div_factorial (L * R)).mul_left (‖X z‖ * R))
      (fun k t ht => by
        have htr : |t| ≤ R := abs_le.mpr ht
        refine (picard_diff_le hL hLip z k t).trans ?_
        have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
        calc ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
            ≤ ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hpos hfac
          _ ≤ ‖X z‖ * L ^ k * R ^ (k + 1) / (Nat.factorial k : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htr _) (by positivity))
                hpos.le
          _ = ‖X z‖ * R * ((L * R) ^ k / (Nat.factorial k : ℝ)) := by
              rw [mul_pow, pow_succ]; ring)
    have hcont_sum : ContinuousOn
        (fun t => ∑' k : ℕ, (picard X z (k + 1) t - picard X z k t)) (Set.Icc (-R) R) :=
      hunif.continuousOn (Eventually.of_forall fun m : ℕ => by
        induction m with
        | zero => simpa using continuousOn_const
        | succ m ih =>
          have hadd := ih.add (((picard_continuous hXc z (m + 1)).sub
            (picard_continuous hXc z m)).continuousOn)
          exact hadd.congr fun t _ => by simp only [Pi.add_apply, Pi.sub_apply,
            Finset.sum_range_succ]).frequently
    exact continuousOn_const.add hcont_sum
  exact hcont_on.continuousAt (Icc_mem_nhds (by have := neg_abs_le t₀; linarith)
    (by have := le_abs_self t₀; linarith))

/-- `globalFlow X z` solves the integral equation `γ(t) = z + ∫_0^t X(γ(s)) ds` for all `t ∈ ℝ`.
-/
theorem globalFlow_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) (t : ℝ) :
    globalFlow X z t = z + ∫ s in (0 : ℝ)..t, X (globalFlow X z s) := by
  have hXc : Continuous X := lipschitz_continuous hL hLip
  have hfc := globalFlow_continuous hL hLip z
  have hunif : TendstoUniformlyOn (fun k s => picard X z k s) (globalFlow X z) atTop
      (Set.Icc (-|t|) |t|) := by
    have ht := tendstoUniformlyOn_tsum_nat
      (f := fun k s => picard X z (k + 1) s - picard X z k s)
      (u := fun k => ‖X z‖ * |t| * ((L * |t|) ^ k / (Nat.factorial k : ℝ)))
      (s := Set.Icc (-|t|) |t|)
      ((Real.summable_pow_div_factorial (L * |t|)).mul_left (‖X z‖ * |t|))
      (fun k s hs => by
        have hsr : |s| ≤ |t| := abs_le.mpr hs
        refine (picard_diff_le hL hLip z k s).trans ?_
        have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        calc ‖X z‖ * L ^ k * |s| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
            ≤ ‖X z‖ * L ^ k * |s| ^ (k + 1) / (Nat.factorial k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ ≤ ‖X z‖ * L ^ k * |t| ^ (k + 1) / (Nat.factorial k : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hsr _) (by positivity))
                (by positivity)
          _ = ‖X z‖ * |t| * ((L * |t|) ^ k / (Nat.factorial k : ℝ)) := by
              rw [mul_pow, pow_succ]; ring)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with k hk s hs
    have htel : z + ∑ i ∈ Finset.range k, (picard X z (i + 1) s - picard X z i s) =
        picard X z k s := by
      rw [Finset.sum_range_sub (fun i => picard X z i s) k]; simp [picard]
    have hk' := hk s hs
    rw [dist_eq_norm] at hk' ⊢
    rw [globalFlow, ← htel, add_sub_add_left_eq_sub]
    simpa [Finset.sum_sub_distrib] using hk'
  have hint_lim : Tendsto (fun k => ∫ s in (0 : ℝ)..t, X (picard X z k s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, X (globalFlow X z s))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ := ε / ((L + 1) * (|t| + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (f := fun s => X (picard X z k s)) (g := fun s => X (globalFlow X z s))
      ((hXc.comp (picard_continuous hXc z k)).intervalIntegrable 0 t)
      ((hXc.comp hfc).intervalIntegrable 0 t)]
    have hbd : ∀ s ∈ Set.Icc (-|t|) |t|,
        ‖X (picard X z k s) - X (globalFlow X z s)‖ ≤ L * δ := fun s hs =>
      (hLip _ _).trans (mul_le_mul_of_nonneg_left
        (by have := hN k hk s hs; rw [dist_comm, dist_eq_norm] at this; exact this.le) hL)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := L * δ) fun s hs => by
        apply hbd s
        rw [Set.uIoc_eq_union] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [abs_nonneg t], h2.trans (le_abs_self t)⟩
        · exact ⟨(neg_abs_le t).trans h1.le, by linarith [abs_nonneg t]⟩
    rw [sub_zero] at hnorm
    calc ‖∫ s in (0 : ℝ)..t, (X (picard X z k s) - X (globalFlow X z s))‖
        ≤ L * δ * |t| := hnorm
      _ < (L + 1) * δ * (|t| + 1) := by
          have : L * δ * |t| ≤ L * δ * (|t| + 1) := by nlinarith [hδ, hL]
          nlinarith [hδ, abs_nonneg t]
      _ = ε := by dsimp only [δ]; field_simp [show L + 1 ≠ 0 by linarith,
          show |t| + 1 ≠ 0 by positivity]
  have hlhs := picard_tendsto_globalFlow hL hLip z t
  have hrhs := (hint_lim.const_add z)
  exact tendsto_nhds_unique (hlhs.comp (tendsto_add_atTop_nat 1)) hrhs

/-- `globalFlow X z` satisfies the ODE `d/dt Φ_t(z) = X(Φ_t(z))` for all `t ∈ ℝ`. -/
theorem hasDerivAt_globalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) (t : ℝ) :
    HasDerivAt (globalFlow X z) (X (globalFlow X z t)) t := by
  have hXc : Continuous X := lipschitz_continuous hL hLip
  have hfc := hXc.comp (globalFlow_continuous hL hLip z)
  have hI : HasDerivAt (fun t' => ∫ s in (0 : ℝ)..t', X (globalFlow X z s))
      (X (globalFlow X z t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 t)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
  have heq : globalFlow X z = fun t' => z + ∫ s in (0 : ℝ)..t', X (globalFlow X z s) :=
    funext (globalFlow_integral_eq hL hLip z)
  have h1 : HasDerivAt (fun t' => z + ∫ s in (0 : ℝ)..t', X (globalFlow X z s))
      (X (globalFlow X z t)) t := hI.const_add z
  rw [← heq] at h1
  exact h1

/-- **Global uniqueness (Grönwall)**: any two solutions to `γ' = X(γ)` with `γ₁(0) = γ₂(0)`
agree identically on `ℝ`. -/
theorem ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {L : ℝ} (_hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖)
    {γ₁ γ₂ : ℝ → E}
    (h1 : ∀ t, HasDerivAt γ₁ (X (γ₁ t)) t)
    (h2 : ∀ t, HasDerivAt γ₂ (X (γ₂ t)) t)
    (h0 : γ₁ 0 = γ₂ 0) : γ₁ = γ₂ := by
  ext t
  have hpos : ∀ (f g : ℝ → E), (∀ s, HasDerivAt f (X (f s)) s) →
      (∀ s, HasDerivAt g (X (g s)) s) → f 0 = g 0 →
      ∀ s ≥ 0, f s = g s := fun f g hf hg hfg s hs => by
    have hgron : ‖f s - g s‖ ≤ ‖f 0 - g 0‖ * Real.exp (L * s) := by
      have hfd : ∀ r, HasDerivAt (fun r => f r - g r) (X (f r) - X (g r)) r :=
        fun r => (hf r).sub (hg r)
      have hfc : ContinuousOn (fun r => f r - g r) (Set.Icc 0 s) :=
        fun r _ => (hfd r).continuousAt.continuousWithinAt
      have h := norm_le_gronwallBound_of_norm_deriv_right_le hfc
        (fun r _ => (hfd r).hasDerivWithinAt) le_rfl
        (fun r _ => show ‖X (f r) - X (g r)‖ ≤ L * ‖f r - g r‖ + 0 by
          rw [add_zero]; exact hLip (f r) (g r)) s ⟨hs, le_rfl⟩
      simpa [gronwallBound_ε0] using h
    rw [hfg, sub_self, norm_zero, zero_mul] at hgron
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)
  by_cases ht : 0 ≤ t
  · exact hpos γ₁ γ₂ h1 h2 h0 t ht
  · push Not at ht
    have hneg : ∀ (f g : ℝ → E), (∀ s, HasDerivAt f (X (f s)) s) →
        (∀ s, HasDerivAt g (X (g s)) s) → f 0 = g 0 →
        ∀ s ≥ 0, f (-s) = g (-s) := fun f g hf hg hfg s hs => by
      have hfd : ∀ r, HasDerivAt (fun r => f (-r) - g (-r))
          (-(X (f (-r)) - X (g (-r)))) r := fun r => by
        have h1' : HasDerivAt (f ∘ Neg.neg) (-X (f (-r))) r := by
          simpa using (hf (-r)).scomp r (hasDerivAt_neg r)
        have h2' : HasDerivAt (g ∘ Neg.neg) (-X (g (-r))) r := by
          simpa using (hg (-r)).scomp r (hasDerivAt_neg r)
        exact (h1'.sub h2').congr_deriv (by abel)
      have hfc : ContinuousOn (fun r => f (-r) - g (-r)) (Set.Icc 0 s) :=
        fun r _ => (hfd r).continuousAt.continuousWithinAt
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := L) (ε := 0) hfc
        (fun r _ => (hfd r).hasDerivWithinAt) (by simp [hfg])
        (fun r _ => show ‖-(X (f (-r)) - X (g (-r)))‖ ≤ L * ‖f (-r) - g (-r)‖ + 0 by
          rw [norm_neg, add_zero]; exact hLip (f (-r)) (g (-r))) s ⟨hs, le_rfl⟩
      rw [gronwallBound_ε0_δ0] at hgron
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hgron))
    simpa using hneg γ₁ γ₂ h1 h2 h0 (-t) (by linarith)

/-- **One-parameter group law**: `Φ_t(Φ_s(z)) = Φ_{t + s}(z)`. -/
theorem globalFlow_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ L * ‖x - y‖) (z : E) (t s : ℝ) :
    globalFlow X (globalFlow X z s) t = globalFlow X z (t + s) := by
  have heq := ode_unique hL hLip
    (γ₁ := fun t' => globalFlow X (globalFlow X z s) t')
    (γ₂ := fun t' => globalFlow X z (t' + s))
    (fun t' => hasDerivAt_globalFlow hL hLip _ t')
    (fun t' => by
      have hd : HasDerivAt (globalFlow X z ∘ fun x => x + s) (X (globalFlow X z (t' + s))) t' := by
        simpa using (hasDerivAt_globalFlow hL hLip z (t' + s)).scomp t'
          ((hasDerivAt_id t').add_const s)
      exact hd)
    (by simp [globalFlow_zero])
  exact congrFun heq t

/-- Global Hamiltonian flow `Φ_t` generated by `hamVecField n p`. -/
def hamFlow (n : ℕ) (p : Rn n × Rn n → ℝ) (t : ℝ) (z : Rn n × Rn n) : Rn n × Rn n :=
  globalFlow (hamVecField n p) z t

/-- **Liouville transport identity**: along a Hamiltonian flow,
`d/dt a(Φ_t(z)) = {a, p}(Φ_t(z))`. -/
theorem hasDerivAt_comp_hamFlow (n : ℕ) (a p : Rn n × Rn n → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖hamVecField n p x - hamVecField n p y‖ ≤ L * ‖x - y‖)
    (ha : ∀ w, DifferentiableAt ℝ a w) (z : Rn n × Rn n) (t : ℝ) :
    HasDerivAt (fun s => a (hamFlow n p s z))
      (poissonBracket n a p (hamFlow n p t z)) t := by
  rw [poissonBracket_eq_fderiv_hamVecField]
  exact (ha (hamFlow n p t z)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_globalFlow hL hLip z t)

/-- **Energy conservation**: `p(Φ_t(z)) = p(z)` for all `t ∈ ℝ`. -/
theorem hamFlow_energy_conserved (n : ℕ) (p : Rn n × Rn n → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖hamVecField n p x - hamVecField n p y‖ ≤ L * ‖x - y‖)
    (hp : ∀ w, DifferentiableAt ℝ p w) (z : Rn n × Rn n) (t : ℝ) :
    p (hamFlow n p t z) = p z := by
  have hd : ∀ s, HasDerivAt (fun s' => p (hamFlow n p s' z)) 0 s := fun s => by
    simpa [poissonBracket_self] using hasDerivAt_comp_hamFlow n p p hL hLip hp z s
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [hamFlow, globalFlow_zero] using hc

/-- Classical harmonic oscillator Hamiltonian `H_cl(q, p) = (‖q‖² + ‖p‖²) / 2`. -/
def harmOscCl (n : ℕ) (z : Rn n × Rn n) : ℝ := (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2

/-- The Hamiltonian vector field of `harmOscCl n` is `X_H(q, p) = (p, -q)`. -/
theorem hamVecField_harmOscCl (n : ℕ) (z : Rn n × Rn n) :
    hamVecField n (harmOscCl n) z = (z.2, -z.1) := by
  have hD : HasFDerivAt (harmOscCl n)
      ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ (Rn n) (Rn n)) +
       (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ (Rn n) (Rn n))) z := by
    have h1 := ((hasFDerivAt_id z.1).norm_sq).comp z
      (ContinuousLinearMap.fst ℝ (Rn n) (Rn n)).hasFDerivAt
    have h2 := ((hasFDerivAt_id z.2).norm_sq).comp z
      (ContinuousLinearMap.snd ℝ (Rn n) (Rn n)).hasFDerivAt
    have hsum := (h1.add h2).const_mul (1 / 2 : ℝ)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      dsimp only [Function.comp_apply, id_eq, Pi.add_apply]; unfold harmOscCl; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [innerSL_apply_apply])
  apply Prod.ext
  · ext j; change fderiv ℝ (harmOscCl n) z (0, EuclideanSpace.single j 1) = z.2 j
    rw [hD.fderiv]; simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  · ext j; change -fderiv ℝ (harmOscCl n) z (EuclideanSpace.single j 1, 0) = -z.1 j
    rw [hD.fderiv]; simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

/-- **Exact harmonic oscillator flow**: `hamFlow n (harmOscCl n) t z = sympAction (harmRot n t) z`.
-/
theorem hamFlow_harmOsc (n : ℕ) (t : ℝ) (z : Rn n × Rn n) :
    hamFlow n (harmOscCl n) t z = sympAction (harmRot n t) z := by
  have hLip : ∀ x y : Rn n × Rn n,
      ‖hamVecField n (harmOscCl n) x - hamVecField n (harmOscCl n) y‖ ≤ 1 * ‖x - y‖ := by
    intro x y; rw [hamVecField_harmOscCl, hamVecField_harmOscCl, one_mul]
    refine max_le (le_max_right _ _) ?_
    change ‖-x.1 - -y.1‖ ≤ ‖x - y‖
    rw [neg_sub_neg, norm_sub_rev]; exact le_max_left _ _
  have hrot_eq : ∀ s : ℝ, sympAction (harmRot n s) z =
      (Real.cos s • z.1 + Real.sin s • z.2, -(Real.sin s • z.1) + Real.cos s • z.2) := fun s => by
    apply Prod.ext <;> ext j <;>
      simp [sympAction, harmRot, Matrix.fromBlocks_mulVec, sumToPhase, phaseToSum,
        Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hrot_deriv : ∀ s : ℝ, HasDerivAt (fun s' => sympAction (harmRot n s') z)
      (hamVecField n (harmOscCl n) (sympAction (harmRot n s) z)) s := fun s => by
    rw [hamVecField_harmOscCl, hrot_eq s]
    have h1 : HasDerivAt (fun s' => Real.cos s' • z.1 + Real.sin s' • z.2)
        (-(Real.sin s • z.1) + Real.cos s • z.2) s := by
      have hc := (Real.hasDerivAt_cos s).smul_const z.1
      have hs := (Real.hasDerivAt_sin s).smul_const z.2
      exact (hc.add hs).congr_deriv (by rw [neg_smul])
    have h2 : HasDerivAt (fun s' => -(Real.sin s' • z.1) + Real.cos s' • z.2)
        (-(Real.cos s • z.1 + Real.sin s • z.2)) s := by
      have hs := ((Real.hasDerivAt_sin s).smul_const z.1).neg
      have hc := (Real.hasDerivAt_cos s).smul_const z.2
      exact (hs.add hc).congr_deriv (by rw [neg_add, neg_smul])
    have hprod : HasDerivAt
        (fun s' => (Real.cos s' • z.1 + Real.sin s' • z.2,
          -(Real.sin s' • z.1) + Real.cos s' • z.2))
        ((-(Real.sin s • z.1) + Real.cos s • z.2),
          -(Real.cos s • z.1 + Real.sin s • z.2)) s :=
      (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
    exact hprod.congr_of_eventuallyEq (Eventually.of_forall hrot_eq)
  have heq := ode_unique (L := 1) (by norm_num) hLip
    (γ₁ := fun s => hamFlow n (harmOscCl n) s z)
    (γ₂ := fun s => sympAction (harmRot n s) z)
    (fun s => hasDerivAt_globalFlow (by norm_num) hLip z s)
    hrot_deriv
    (by simp [hamFlow, globalFlow_zero, harmRot_zero, sympAction_one])
  exact congrFun heq t

end BotgeQuantum2Lean.SpectralAsymptotics
