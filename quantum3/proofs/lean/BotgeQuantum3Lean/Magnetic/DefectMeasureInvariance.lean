/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Magnetic.SemiclassicalMeasures
public import BotgeQuantum2Lean.SpectralAsymptotics.Egorov

/-!
# Quasimode Localization, Poisson Invariance, and Egorov Flow Invariance of Defect Measures

Connects semiclassical defect measures to Hamiltonian dynamics and quasimodes:

* `norm_unitaryExp_sub_phase_le`: Duhamel estimate
  `‖U_ℏ(-t) ψ - e^{-i t E / ℏ} ψ‖ ≤ (|t| / ℏ) ‖(H - E) ψ‖` for any self-adjoint bounded `H`.
* `defectMeasure_characteristic_localization`: `o(1)` quasimodes annihilate
  `Op_ℏ^ℱ((a p - E a))` in the semiclassical limit.
* `measure_support_energy_shell`: `∫ (p - E)² dμ = 0` implies `μ {p ≠ E} = 0`.
* `defectMeasure_poisson_invariance`: `o(ℏ)` quasimodes satisfy
  `⟪ψ_k, Op_{ℏ_k}^ℱ(B₁(F_H, F_a)) ψ_k⟫ → 0` (infinitesimal invariance `{p, a} μ = 0`).
* `defectMeasure_egorov_flow_invariance`: finite-time Liouville flow invariance
  `⟪ψ_k, Op_{ℏ_k}^ℱ(F t) ψ_k⟫ - ⟪ψ_k, Op_{ℏ_k}^ℱ(F 0) ψ_k⟫ → 0` via `Egorov`.
* `harmOsc_eigenstate_wigner_rotation_invariant`: exact harmonic-oscillator flow invariance
  of eigenstate Wigner distributions (including the Gaussian ground state).
* `thm_defect_measure_invariance`: capstone theorem (`thm:q3-defect-measure-invariance`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical
open BotgeQuantum2Lean.SpectralAsymptotics

namespace BotgeQuantum3Lean.Magnetic

/-- **Quasimode propagator phase bound**: for any bounded self-adjoint `H : ℋ →L[ℂ] ℋ`,
`h > 0`, `E : ℝ`, `ψ : ℋ`, and `t : ℝ`,
`‖e^{-i t H / ℏ} ψ - e^{-i t E / ℏ} ψ‖ ≤ (|t| / ℏ) ‖(H - E) ψ‖`. -/
theorem norm_unitaryExp_sub_phase_le {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hsa : H.adjoint = H)
    {h : ℝ} (hh : 0 < h) (E : ℝ) (ψ : ℋ) (t : ℝ) :
    ‖unitaryExp H (t / h) ψ -
        Complex.exp (-Complex.I * ((t * E / h : ℝ) : ℂ)) • ψ‖ ≤
      (|t| / h) * ‖(H - (E : ℂ) • 1) ψ‖ := by
  let g : ℝ → ℋ := fun s =>
    Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ)) • unitaryExp H (s / h) ψ
  have hderiv : ∀ s : ℝ, HasDerivAt g
      ((-Complex.I / (h : ℂ)) •
        (Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ)) •
          unitaryExp H (s / h) ((H - (E : ℂ) • 1) ψ))) s := fun s => by
    have hs1 : HasDerivAt (fun r : ℝ => r / h) (1 / h) s := by
      simpa using (hasDerivAt_id s).div_const h
    have hU_op : HasDerivAt (fun r : ℝ => unitaryExp H (r / h))
        ((1 / h) • ((-(Complex.I • H)) ∘L unitaryExp H (s / h))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_unitaryExp H (s / h)).scomp s ((hasDerivAt_id s).div_const h)
    have hU : HasDerivAt (fun r : ℝ => unitaryExp H (r / h) ψ)
        ((1 / h) • ((-(Complex.I • H)) (unitaryExp H (s / h) ψ))) s := by
      have heval := ((ContinuousLinearMap.apply ℂ ℋ ψ).restrictScalars ℝ).hasFDerivAt
        (x := unitaryExp H (s / h))
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using
        heval.comp_hasDerivAt s hU_op
    have hU' : HasDerivAt (fun r : ℝ => unitaryExp H (r / h) ψ)
        ((-Complex.I / (h : ℂ)) • (unitaryExp H (s / h) (H ψ))) s := by
      have hcomm : H (unitaryExp H (s / h) ψ) = unitaryExp H (s / h) (H ψ) := by
        let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
        have hc : Commute H (NormedSpace.exp (-(Complex.I * ((s / h : ℝ) : ℂ)) • H)) :=
          ((Commute.refl H).smul_right (-(Complex.I * ((s / h : ℝ) : ℂ)))).exp_right
        exact congrFun (congrArg DFunLike.coe hc.eq) ψ
      refine hU.congr_deriv ?_
      rw [neg_apply, smul_apply, hcomm, smul_neg, ← Complex.coe_smul, smul_smul, ← neg_smul]
      congr 1
      push_cast; ring
    have hph : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r * E / h : ℝ) : ℂ)))
        ((Complex.I * (E : ℂ) / (h : ℂ)) *
          Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ))) s := by
      have hlin : HasDerivAt (fun r : ℝ => Complex.I * ((r * E / h : ℝ) : ℂ))
          (Complex.I * (E : ℂ) / (h : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ => r * E / h) (E / h) s := by
          simpa using ((hasDerivAt_id s).mul_const E).div_const h
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul Complex.I
        refine h2.congr_deriv ?_
        simp [mul_div_assoc]
      simpa [mul_comm] using hlin.cexp
    have hp := hph.smul hU'
    refine hp.congr_deriv ?_
    rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul]
    rw [show ((-Complex.I / (h : ℂ)) * Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ)) * (-Complex.I / (h : ℂ)) by ring]
    rw [show (Complex.I * (E : ℂ) / (h : ℂ) * Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ))) =
        -(Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ)) * (-Complex.I / (h : ℂ)) * (E : ℂ)) by
          ring]
    rw [neg_smul, sub_eq_add_neg, smul_smul]
  have hnorm_d : ∀ s : ℝ,
      ‖(-Complex.I / (h : ℂ)) •
        (Complex.exp (Complex.I * ((s * E / h : ℝ) : ℂ)) •
          unitaryExp H (s / h) ((H - (E : ℂ) • 1) ψ))‖ =
      (1 / h) * ‖(H - (E : ℂ) • 1) ψ‖ := fun s => by
    rw [norm_smul, norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Complex.norm_exp,
      show (Complex.I * ((s * E / h : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
      unitaryExp_norm_apply hsa]
  have hmv : ‖g t - g 0‖ ≤ (1 / h) * ‖(H - (E : ℂ) • 1) ψ‖ * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hderiv s).hasDerivWithinAt)
      (fun s _ => (hnorm_d s).le)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  have hg0 : g 0 = ψ := by
    simp [g, unitaryExp_zero]
  rw [hg0, sub_zero, Real.norm_eq_abs] at hmv
  have hphase : ‖g t - ψ‖ =
      ‖unitaryExp H (t / h) ψ -
        Complex.exp (-Complex.I * ((t * E / h : ℝ) : ℂ)) • ψ‖ := by
    have heq : g t - ψ = Complex.exp (Complex.I * ((t * E / h : ℝ) : ℂ)) •
        (unitaryExp H (t / h) ψ -
          Complex.exp (-Complex.I * ((t * E / h : ℝ) : ℂ)) • ψ) := by
      dsimp only [g]
      rw [smul_sub, smul_smul, ← Complex.exp_add,
        show Complex.I * ((t * E / h : ℝ) : ℂ) + -Complex.I * ((t * E / h : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul]
    rw [heq, norm_smul, Complex.norm_exp,
      show (Complex.I * ((t * E / h : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  rw [← hphase]
  exact hmv.trans_eq (by ring)

/-- **Characteristic-set localization** for `o(1)` quasimodes:
if `‖(H_k - E) ψ_k‖ → 0` and `ℏ_k → 0`, then
`⟪ψ_k, Op_{ℏ_k}^ℱ(F_a ⋆₀ F_H - E F_a) ψ_k⟫ → 0`. -/
theorem defectMeasure_characteristic_localization {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    (F_H F_a : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume) (hFa : Integrable F_a volume)
    (h1 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| * ‖F_a p.1‖ * ‖F_H p.2‖) (volume.prod volume))
    (E : ℝ)
    (hquasi : Tendsto (fun k =>
      ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖) atTop (𝓝 0)) :
    Tendsto (fun k =>
      ⟪ψ k, weylOpHSymp n (h k) (hh k)
        (moyalConv n 0 F_a F_H - (E : ℂ) • F_a)
        ((moyalConv_integrable 0 hFa hFH).1.sub (hFa.smul (E : ℂ))) (ψ k)⟫_ℂ)
      atTop (𝓝 0) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  set C1 : ℝ := (1 / 2) * (2 * Real.pi)⁻¹ ^ (4 * n) *
    ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
      |sympForm p.1 p.2| * ‖F_a p.1‖ * ‖F_H p.2‖ ∂(volume.prod volume)
  set CA : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖F_a w‖
  refine squeeze_zero_norm (a := fun k =>
    M * (CA * ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖) +
      (h k * C1) * M ^ 2) (fun k => ?_) ?_
  · have hPk_eq : weylOpHSymp n (h k) (hh k)
        (moyalConv n 0 F_a F_H - (E : ℂ) • F_a)
        ((moyalConv_integrable 0 hFa hFH).1.sub (hFa.smul (E : ℂ))) =
        weylOpHSymp n (h k) (hh k) (moyalConv n 0 F_a F_H)
          (moyalConv_integrable 0 hFa hFH).1 -
          (E : ℂ) • weylOpHSymp n (h k) (hh k) F_a hFa := by
      rw [weylOpHSymp_sub n (h k) (hh k) _ _ (moyalConv_integrable 0 hFa hFH).1 (hFa.smul (E : ℂ)),
        weylOpHSymp_smul n (h k) (hh k) (E : ℂ) F_a hFa]
    let Ak := weylOpHSymp n (h k) (hh k) F_a hFa
    let Hk := weylOpHSymp n (h k) (hh k) F_H hFH
    let Mk := weylOpHSymp n (h k) (hh k) (moyalConv n 0 F_a F_H)
      (moyalConv_integrable 0 hFa hFH).1
    have hsplit : Mk - (E : ℂ) • Ak = Ak ∘L (Hk - (E : ℂ) • 1) - (Ak ∘L Hk - Mk) := by
      refine ContinuousLinearMap.ext fun u => ?_
      change Mk u - (E : ℂ) • Ak u = Ak (Hk u - (E : ℂ) • u) - (Ak (Hk u) - Mk u)
      rw [map_sub, map_smul]; abel
    have hcomp : ‖Ak ∘L Hk - Mk‖ ≤ h k * C1 :=
      (norm_weylOpHSymp_comp_sub_mul_le (hh k) hFa hFH h1).trans_eq (by dsimp only [C1]; ring)
    have hAk_bd : ‖Ak‖ ≤ CA := norm_weylOpHSymp_le n (h k) (hh k) F_a hFa
    have hsq : ‖ψ k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
    rw [hPk_eq, hsplit, sub_apply, inner_sub_right]
    have hC1_nn : 0 ≤ C1 := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
    have hCA_nn : 0 ≤ CA := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    have h1_bd : ‖⟪ψ k, (Ak ∘L (Hk - (E : ℂ) • 1)) (ψ k)⟫_ℂ‖ ≤
        M * (CA * ‖(Hk - (E : ℂ) • 1) (ψ k)‖) := by
      calc ‖⟪ψ k, Ak ((Hk - (E : ℂ) • 1) (ψ k))⟫_ℂ‖
          ≤ ‖ψ k‖ * ‖Ak ((Hk - (E : ℂ) • 1) (ψ k))‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ k‖ * (‖Ak‖ * ‖(Hk - (E : ℂ) • 1) (ψ k)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ M * (CA * ‖(Hk - (E : ℂ) • 1) (ψ k)‖) :=
            mul_le_mul (hM k) (mul_le_mul_of_nonneg_right hAk_bd (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM_nn
    have h2_bd : ‖⟪ψ k, (Ak ∘L Hk - Mk) (ψ k)⟫_ℂ‖ ≤ (h k * C1) * M ^ 2 := by
      calc ‖⟪ψ k, (Ak ∘L Hk - Mk) (ψ k)⟫_ℂ‖
          ≤ ‖ψ k‖ * ‖(Ak ∘L Hk - Mk) (ψ k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Ak ∘L Hk - Mk‖ * ‖ψ k‖ ^ 2 := by
            have := ContinuousLinearMap.le_opNorm (Ak ∘L Hk - Mk) (ψ k)
            nlinarith [norm_nonneg (ψ k)]
        _ ≤ (h k * C1) * M ^ 2 :=
            mul_le_mul hcomp hsq (sq_nonneg _) (mul_nonneg (hh k).le hC1_nn)
    exact (norm_sub_le _ _).trans (add_le_add h1_bd h2_bd)
  · have ht1 : Tendsto (fun k => M * (CA *
        ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖)) atTop (𝓝 0) := by
      simpa using (hquasi.const_mul CA).const_mul M
    have ht2 : Tendsto (fun k => (h k * C1) * M ^ 2) atTop (𝓝 0) := by
      simpa using (hh0.mul_const C1).mul_const (M ^ 2)
    simpa using ht1.add ht2

/-- Measure-theoretic support localization: if `∫ (p - E)² dμ = 0`, then `μ {z | p z ≠ E} = 0`. -/
theorem measure_support_energy_shell {n : ℕ} (μ : Measure (Rn n × Rn n))
    (p : Rn n × Rn n → ℝ) (E : ℝ)
    (hint : Integrable (fun z => (p z - E) ^ 2) μ)
    (hzero : ∫ z, (p z - E) ^ 2 ∂μ = 0) :
    μ {z | p z ≠ E} = 0 := by
  have hae : (fun z => (p z - E) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hzero
  have hae' : ∀ᵐ z ∂μ, (p z - E) ^ 2 = 0 := hae
  rw [ae_iff] at hae'
  refine measure_mono_null ?_ hae'
  intro z hz hsq
  exact hz (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Abstract operator bound for infinitesimal Poisson-bracket quasimode invariance. -/
private theorem poisson_inner_bound {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (Hk Ak Pk : ℋ →L[ℂ] ℋ) {hk C3 CA M : ℝ} (E : ℝ) (ψk : ℋ)
    (hhk : 0 < hk) (hC3 : 0 ≤ C3) (hCA : 0 ≤ CA) (hM_nn : 0 ≤ M)
    (hsa : Hk.adjoint = Hk) (hψ : ‖ψk‖ ≤ M) (hAk : ‖Ak‖ ≤ CA)
    (hst : ‖(Hk ∘L Ak - Ak ∘L Hk) + (Complex.I * (hk : ℂ)) • Pk‖ ≤ hk ^ 3 * C3) :
    ‖⟪ψk, Pk ψk⟫_ℂ‖ ≤
      2 * M * CA * (‖(Hk - (E : ℂ) • 1) ψk‖ / hk) + hk ^ 2 * C3 * M ^ 2 := by
  let r := (Hk - (E : ℂ) • 1) ψk
  have hcomm_eq : (Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk) - Pk =
      (Complex.I / (hk : ℂ)) • ((Hk ∘L Ak - Ak ∘L Hk) + (Complex.I * (hk : ℂ)) • Pk) := by
    rw [smul_add, smul_smul]
    have hc : (Complex.I / (hk : ℂ)) * (Complex.I * (hk : ℂ)) = -1 := by
      have hne : (hk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhk.ne'
      field_simp [hne]; rw [sq]; exact Complex.I_mul_I
    rw [hc, neg_one_smul, sub_eq_add_neg]
  have hcomm_bd : ‖(Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk) - Pk‖ ≤ hk ^ 2 * C3 := by
    have hn : ‖Complex.I / (hk : ℂ)‖ = 1 / hk := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hhk.le]
    rw [hcomm_eq, norm_smul, hn]
    exact (mul_le_mul_of_nonneg_left hst (by positivity)).trans_eq (by field_simp [hhk.ne'])
  have hpair : ⟪ψk, (Hk ∘L Ak - Ak ∘L Hk) ψk⟫_ℂ = ⟪r, Ak ψk⟫_ℂ - ⟪ψk, Ak r⟫_ℂ := by
    have h1 : ⟪ψk, Hk (Ak ψk)⟫_ℂ = ⟪Hk ψk, Ak ψk⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
    have h2 : ⟪r, Ak ψk⟫_ℂ = ⟪Hk ψk, Ak ψk⟫_ℂ - (E : ℂ) * ⟪ψk, Ak ψk⟫_ℂ := by
      change ⟪Hk ψk - (E : ℂ) • ψk, Ak ψk⟫_ℂ = _
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    have h3 : ⟪ψk, Ak r⟫_ℂ = ⟪ψk, Ak (Hk ψk)⟫_ℂ - (E : ℂ) * ⟪ψk, Ak ψk⟫_ℂ := by
      change ⟪ψk, Ak (Hk ψk - (E : ℂ) • ψk)⟫_ℂ = _
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right]
    rw [sub_apply, inner_sub_right]
    change ⟪ψk, Hk (Ak ψk)⟫_ℂ - ⟪ψk, Ak (Hk ψk)⟫_ℂ = ⟪r, Ak ψk⟫_ℂ - ⟪ψk, Ak r⟫_ℂ
    linear_combination h1 - h2 + h3
  have hcomm_in : ‖⟪ψk, ((Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk)) ψk⟫_ℂ‖ ≤
      2 * M * CA * (‖r‖ / hk) := by
    rw [smul_apply, inner_smul_right, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hhk.le, hpair]
    have h1_bd : ‖⟪r, Ak ψk⟫_ℂ‖ ≤ ‖r‖ * (CA * M) :=
      calc ‖⟪r, Ak ψk⟫_ℂ‖ ≤ ‖r‖ * ‖Ak ψk‖ := norm_inner_le_norm _ _
        _ ≤ ‖r‖ * (‖Ak‖ * ‖ψk‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Ak ψk) (norm_nonneg r)
        _ ≤ ‖r‖ * (CA * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAk hψ (norm_nonneg ψk) hCA) (norm_nonneg r)
    have h2_bd : ‖⟪ψk, Ak r⟫_ℂ‖ ≤ M * (CA * ‖r‖) :=
      calc ‖⟪ψk, Ak r⟫_ℂ‖ ≤ ‖ψk‖ * ‖Ak r‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψk‖ * (‖Ak‖ * ‖r‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Ak r) (norm_nonneg ψk)
        _ ≤ M * (CA * ‖r‖) :=
            mul_le_mul hψ (mul_le_mul_of_nonneg_right hAk (norm_nonneg r))
              (mul_nonneg (norm_nonneg Ak) (norm_nonneg r)) hM_nn
    calc (1 / hk) * ‖⟪r, Ak ψk⟫_ℂ - ⟪ψk, Ak r⟫_ℂ‖
        ≤ (1 / hk) * (‖⟪r, Ak ψk⟫_ℂ‖ + ‖⟪ψk, Ak r⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (1 / hk) * (‖r‖ * (CA * M) + M * (CA * ‖r‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_bd h2_bd) (by positivity)
      _ = 2 * M * CA * (‖r‖ / hk) := by ring
  have hrem : ‖⟪ψk, ((Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk) - Pk) ψk⟫_ℂ‖ ≤
      hk ^ 2 * C3 * M ^ 2 := by
    let D : ℋ →L[ℂ] ℋ := (Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk) - Pk
    have hsq : ‖ψk‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg ψk) hψ 2
    calc ‖⟪ψk, D ψk⟫_ℂ‖
        ≤ ‖ψk‖ * ‖D ψk‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψk‖ * (‖D‖ * ‖ψk‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm D ψk) (norm_nonneg ψk)
      _ = ‖D‖ * ‖ψk‖ ^ 2 := by ring
      _ ≤ hk ^ 2 * C3 * M ^ 2 :=
          mul_le_mul hcomm_bd hsq (sq_nonneg _) (mul_nonneg (sq_nonneg _) hC3)
  have hsplit_in : ⟪ψk, Pk ψk⟫_ℂ =
      ⟪ψk, ((Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk)) ψk⟫_ℂ -
      ⟪ψk, ((Complex.I / (hk : ℂ)) • (Hk ∘L Ak - Ak ∘L Hk) - Pk) ψk⟫_ℂ := by
    rw [sub_apply, inner_sub_right]; ring
  rw [hsplit_in]
  exact (norm_sub_le _ _).trans (add_le_add hcomm_in hrem)

/-- **Infinitesimal Poisson-bracket invariance** for `o(ℏ)` quasimodes:
if `H_k` is self-adjoint, `‖(H_k - E) ψ_k‖ / ℏ_k → 0`, and `ℏ_k → 0`, then
`⟪ψ_k, Op_{ℏ_k}^ℱ(B₁(F_H, F_a)) ψ_k⟫ → 0`. -/
theorem defectMeasure_poisson_invariance {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    (F_H F_a : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume) (hFa : Integrable F_a volume)
    (hsa : ∀ k, (weylOpHSymp n (h k) (hh k) F_H hFH).adjoint =
      weylOpHSymp n (h k) (hh k) F_H hFH)
    (h1 : Integrable (moyalConvDeriv n 1 F_H F_a) volume)
    (h3 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F_a p.2‖) (volume.prod volume))
    (E : ℝ)
    (hquasi : Tendsto (fun k =>
      ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k) atTop (𝓝 0)) :
    Tendsto (fun k =>
      ⟪ψ k, weylOpHSymp n (h k) (hh k) (moyalConvDeriv n 1 F_H F_a) h1 (ψ k)⟫_ℂ)
      atTop (𝓝 0) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  let C3 : ℝ := (1 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) *
    ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F_a p.2‖ ∂(volume.prod volume)
  let CA : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖F_a w‖
  have hC3_nn : 0 ≤ C3 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have hCA_nn : 0 ≤ CA :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  refine squeeze_zero_norm (a := fun k =>
    2 * M * CA * (‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k) +
      (h k) ^ 2 * C3 * M ^ 2) (fun k => ?_) ?_
  · have hst := norm_weylOpHSymp_comm_sub_poisson_le (n := n) (h := h k) (hh k) hFH hFa h1 h3
    have hrhs : (h k ^ 3 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F_a p.2‖ ∂(volume.prod volume) =
        (h k) ^ 3 * C3 := by
      dsimp only [C3]; ring
    rw [hrhs] at hst
    exact poisson_inner_bound
      (weylOpHSymp n (h k) (hh k) F_H hFH)
      (weylOpHSymp n (h k) (hh k) F_a hFa)
      (weylOpHSymp n (h k) (hh k) (moyalConvDeriv n 1 F_H F_a) h1)
      E (ψ k) (hh k) hC3_nn hCA_nn hM_nn (hsa k) (hM k)
      (norm_weylOpHSymp_le n (h k) (hh k) F_a hFa) hst
  · have ht1 : Tendsto (fun k => 2 * M * CA *
        (‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k)) atTop (𝓝 0) := by
      simpa using hquasi.const_mul (2 * M * CA)
    have ht2 : Tendsto (fun k => (h k) ^ 2 * C3 * M ^ 2) atTop (𝓝 0) := by
      simpa using ((hh0.pow 2).mul_const C3).mul_const (M ^ 2)
    simpa using ht1.add ht2

/-- **Finite-time Egorov/Liouville flow invariance** of semiclassical expectations for `o(ℏ)`
quasimodes: for every `t ∈ ℝ`,
`⟪ψ_k, Op_{ℏ_k}^ℱ(F t) ψ_k⟫ - ⟪ψ_k, Op_{ℏ_k}^ℱ(F 0) ψ_k⟫ → 0`. -/
theorem defectMeasure_egorov_flow_invariance {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    (F_H : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume)
    (hsa : ∀ k, (weylOpHSymp n (h k) (hh k) F_H hFH).adjoint =
      weylOpHSymp n (h k) (hh k) F_H hFH)
    (F : ℝ → Rn n × Rn n → ℂ) (hF : ∀ r, Integrable (F r) volume)
    (h1 : ∀ r, Integrable (moyalConvDeriv n 1 F_H (F r)) volume)
    (hLiouv : ∀ k r, HasDerivAt (fun s => weylOpHSymp n (h k) (hh k) (F s) (hF s))
      (weylOpHSymp n (h k) (hh k) (moyalConvDeriv n 1 F_H (F r)) (h1 r)) r)
    (h3 : ∀ r, Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖) (volume.prod volume))
    {C3 : ℝ} (hC3 : 0 ≤ C3)
    (hM3 : ∀ r, ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
      |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F r p.2‖ ∂(volume.prod volume) ≤ C3)
    (E : ℝ)
    (hquasi : Tendsto (fun k =>
      ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun k =>
      ⟪ψ k, weylOpHSymp n (h k) (hh k) (F t) (hF t) (ψ k)⟫_ℂ -
      ⟪ψ k, weylOpHSymp n (h k) (hh k) (F 0) (hF 0) (ψ k)⟫_ℂ) atTop (𝓝 0) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  set CA0 : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖F 0 w‖
  refine squeeze_zero_norm (a := fun k =>
    ((h k) ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 * M ^ 2 +
      2 * M * CA0 * |t| *
        (‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k))
    (fun k => ?_) ?_
  · let Hk := weylOpHSymp n (h k) (hh k) F_H hFH
    let Uk := semiclassicalProp n (h k) (hh k) F_H hFH
    let A0 := weylOpHSymp n (h k) (hh k) (F 0) (hF 0)
    let At := weylOpHSymp n (h k) (hh k) (F t) (hF t)
    let ph : ℂ := Complex.exp (-Complex.I * ((t * E / h k : ℝ) : ℂ))
    have heg : ‖Uk (-t) ∘L A0 ∘L Uk t - At‖ ≤
        ((h k) ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 :=
      egorov_semiclassical_bound n (h k) (hh k) F_H hFH (hsa k) F hF h1
        (hLiouv k) h3 hC3 hM3 t
    have hph_bd : ‖Uk t (ψ k) - ph • ψ k‖ ≤ (|t| / h k) * ‖(Hk - (E : ℂ) • 1) (ψ k)‖ :=
      norm_unitaryExp_sub_phase_le (hsa k) (hh k) E (ψ k) t
    have hph_norm : ‖ph‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hA0_bd : ‖A0‖ ≤ CA0 := norm_weylOpHSymp_le n (h k) (hh k) (F 0) (hF 0)
    have hph_in : ⟪ph • ψ k, A0 (ph • ψ k)⟫_ℂ = ⟪ψ k, A0 (ψ k)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
      have hcc : starRingEnd ℂ ph * ph = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hph_norm]; simp
      rw [hcc, one_mul]
    have hprop_in : ⟪ψ k, (Uk (-t) ∘L A0 ∘L Uk t) (ψ k)⟫_ℂ = ⟪Uk t (ψ k), A0 (Uk t (ψ k))⟫_ℂ := by
      change ⟪ψ k, Uk (-t) (A0 (Uk t (ψ k)))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right]
      dsimp only [Uk, semiclassicalProp]
      rw [unitaryExp_adjoint (hsa k), neg_div]
    have hdiff_prop : ‖⟪Uk t (ψ k), A0 (Uk t (ψ k))⟫_ℂ - ⟪ph • ψ k, A0 (ph • ψ k)⟫_ℂ‖ ≤
        2 * M * CA0 * |t| * (‖(Hk - (E : ℂ) • 1) (ψ k)‖ / h k) := by
      have hsplit : ⟪Uk t (ψ k), A0 (Uk t (ψ k))⟫_ℂ - ⟪ph • ψ k, A0 (ph • ψ k)⟫_ℂ =
          ⟪Uk t (ψ k) - ph • ψ k, A0 (Uk t (ψ k))⟫_ℂ +
          ⟪ph • ψ k, A0 (Uk t (ψ k) - ph • ψ k)⟫_ℂ := by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      have hU_norm : ‖Uk t (ψ k)‖ = ‖ψ k‖ := unitaryExp_norm_apply (hsa k) _ _
      have h1_bd : ‖⟪Uk t (ψ k) - ph • ψ k, A0 (Uk t (ψ k))⟫_ℂ‖ ≤
          ‖Uk t (ψ k) - ph • ψ k‖ * (CA0 * M) := by
        calc _ ≤ ‖Uk t (ψ k) - ph • ψ k‖ * ‖A0 (Uk t (ψ k))‖ := norm_inner_le_norm _ _
          _ ≤ ‖Uk t (ψ k) - ph • ψ k‖ * (‖A0‖ * ‖Uk t (ψ k)‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ _ := by
              rw [hU_norm]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hA0_bd (hM k) (norm_nonneg _)
                (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)))
                (norm_nonneg _)
      have h2_bd : ‖⟪ph • ψ k, A0 (Uk t (ψ k) - ph • ψ k)⟫_ℂ‖ ≤
          M * (CA0 * ‖Uk t (ψ k) - ph • ψ k‖) := by
        calc _ ≤ ‖ph • ψ k‖ * ‖A0 (Uk t (ψ k) - ph • ψ k)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ph • ψ k‖ * (‖A0‖ * ‖Uk t (ψ k) - ph • ψ k‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ _ := by
              rw [norm_smul, hph_norm, one_mul]
              exact mul_le_mul (hM k) (mul_le_mul_of_nonneg_right hA0_bd (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM_nn
      calc _ ≤ ‖Uk t (ψ k) - ph • ψ k‖ * (CA0 * M) + M * (CA0 * ‖Uk t (ψ k) - ph • ψ k‖) :=
            (norm_add_le _ _).trans (add_le_add h1_bd h2_bd)
        _ = 2 * M * CA0 * ‖Uk t (ψ k) - ph • ψ k‖ := by ring
        _ ≤ 2 * M * CA0 * ((|t| / h k) * ‖(Hk - (E : ℂ) • 1) (ψ k)‖) :=
            mul_le_mul_of_nonneg_left hph_bd
              (mul_nonneg (mul_nonneg (by norm_num) hM_nn)
                (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)))
        _ = 2 * M * CA0 * |t| * (‖(Hk - (E : ℂ) • 1) (ψ k)‖ / h k) := by ring
    have hdiff_eg : ‖⟪ψ k, At (ψ k)⟫_ℂ - ⟪ψ k, (Uk (-t) ∘L A0 ∘L Uk t) (ψ k)⟫_ℂ‖ ≤
        ((h k) ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 * M ^ 2 := by
      have hsq : ‖ψ k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
      rw [← inner_sub_right, ← sub_apply]
      let D : L2 (Rn n) →L[ℂ] L2 (Rn n) := At - Uk (-t) ∘L A0 ∘L Uk t
      have hD_norm : ‖D‖ ≤ ((h k) ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 := by
        dsimp only [D]; rw [norm_sub_rev]; exact heg
      calc ‖⟪ψ k, D (ψ k)⟫_ℂ‖
          ≤ ‖ψ k‖ * ‖D (ψ k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ k‖ * (‖D‖ * ‖ψ k‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm D (ψ k)) (norm_nonneg _)
        _ = ‖D‖ * ‖ψ k‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul hD_norm hsq (sq_nonneg _) (by positivity)
    have htot : ⟪ψ k, At (ψ k)⟫_ℂ - ⟪ψ k, A0 (ψ k)⟫_ℂ =
        (⟪ψ k, At (ψ k)⟫_ℂ - ⟪ψ k, (Uk (-t) ∘L A0 ∘L Uk t) (ψ k)⟫_ℂ) +
        (⟪Uk t (ψ k), A0 (Uk t (ψ k))⟫_ℂ - ⟪ph • ψ k, A0 (ph • ψ k)⟫_ℂ) := by
      rw [hprop_in, hph_in]; ring
    rw [htot]
    exact (norm_add_le _ _).trans (add_le_add hdiff_eg hdiff_prop)
  · have ht1 : Tendsto (fun k =>
        ((h k) ^ 2 / 24) * |t| * (2 * Real.pi)⁻¹ ^ (4 * n) * C3 * M ^ 2) atTop (𝓝 0) := by
      simpa using (((((hh0.pow 2).div_const 24).mul_const |t|).mul_const
        ((2 * Real.pi)⁻¹ ^ (4 * n))).mul_const C3).mul_const (M ^ 2)
    have ht2 : Tendsto (fun k => 2 * M * CA0 * |t| *
        (‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k)) atTop (𝓝 0) := by
      simpa using hquasi.const_mul (2 * M * CA0 * |t|)
    simpa using ht1.add ht2

/-- **Exact harmonic-oscillator flow invariance** of eigenstate Wigner distributions:
if `mehlerOp n t ψ = e^{-i E t} ψ` for all `t`, then for every `a ∈ L¹(ℝ^{2n})` and `t ∈ ℝ`,
`∫ a(Φ_t(z)) W(ψ, ψ)(z) dz = ∫ a(z) W(ψ, ψ)(z) dz`. -/
theorem harmOsc_eigenstate_wigner_rotation_invariant (n : ℕ) (ψ : L2 (Rn n)) (E : ℝ)
    (heig : ∀ t : ℝ, mehlerOp n t ψ = Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • ψ)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (t : ℝ) :
    ∫ z, a (hamFlow n (harmOscCl n) t z) * wignerTransform ψ ψ z =
      ∫ z, a z * wignerTransform ψ ψ z := by
  have heq := congrFun (congrArg DFunLike.coe (egorov_harmOsc_exact n a ha t)) ψ
  have hin := congrArg (fun u => ⟪ψ, u⟫_ℂ) heq
  rw [inner_weylOp1_eq_integral_wigner] at hin
  have hL : ⟪ψ, ((mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap ∘L
        weylOp1 n a ha ∘L (mehlerOp n t).toLinearIsometry.toContinuousLinearMap) ψ⟫_ℂ =
      ∫ z, a z * wignerTransform ψ ψ z := by
    change ⟪ψ, mehlerOp n (-t) (weylOp1 n a ha (mehlerOp n t ψ))⟫_ℂ = _
    have hadj : ⟪ψ, mehlerOp n (-t) (weylOp1 n a ha (mehlerOp n t ψ))⟫_ℂ =
        ⟪mehlerOp n t ψ, weylOp1 n a ha (mehlerOp n t ψ)⟫_ℂ := by
      have := (mehlerOp n (-t)).symm.inner_map_map ψ
        (mehlerOp n (-t) (weylOp1 n a ha (mehlerOp n t ψ)))
      rw [(mehlerOp n (-t)).symm_apply_apply] at this
      have hinv : (mehlerOp n (-t)).symm ψ = mehlerOp n t ψ := by
        have := congrFun (congrArg DFunLike.coe (mehlerOp_adjoint n (-t))) ψ
        rw [neg_neg] at this
        change (mehlerOp n (-t)).toLinearIsometry.toContinuousLinearMap.adjoint ψ = _ at *
        exact (mehlerOp n (-t)).symm_apply_eq.mpr (by
          rw [← mehlerOp_add, neg_add_cancel, mehlerOp_zero])
      rw [hinv] at this
      exact this.symm
    rw [hadj, heig t, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hcc : starRingEnd ℂ (Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
    rw [hcc, one_mul, inner_weylOp1_eq_integral_wigner]
  rw [hL] at hin
  exact hin.symm

/-- **Theorem 3.4 (`thm:q3-defect-measure-invariance`)**:
Bundles the quasimode propagator phase bound, characteristic-set localization and energy-shell
support vanishing, infinitesimal Poisson-bracket invariance, finite-time Egorov/Liouville flow
invariance, and exact harmonic-oscillator eigenstate Wigner invariance. -/
theorem thm_defect_measure_invariance {n : ℕ} :
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      {H : ℋ →L[ℂ] ℋ}, H.adjoint = H → ∀ {h : ℝ}, 0 < h → ∀ (E : ℝ) (ψ : ℋ) (t : ℝ),
        ‖unitaryExp H (t / h) ψ -
            Complex.exp (-Complex.I * ((t * E / h : ℝ) : ℂ)) • ψ‖ ≤
          (|t| / h) * ‖(H - (E : ℂ) • 1) ψ‖) ∧
    (∀ (μ : Measure (Rn n × Rn n)) (p : Rn n × Rn n → ℝ) (E : ℝ),
      Integrable (fun z => (p z - E) ^ 2) μ →
      ∫ z, (p z - E) ^ 2 ∂μ = 0 → μ {z | p z ≠ E} = 0) ∧
    (∀ {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}, Tendsto h atTop (𝓝 0) →
      ∀ {ψ : ℕ → L2 (Rn n)} {M : ℝ}, (∀ k, ‖ψ k‖ ≤ M) →
      ∀ (F_H F_a : Rn n × Rn n → ℂ) (hFH : Integrable F_H volume), Integrable F_a volume →
        (∀ k, (weylOpHSymp n (h k) (hh k) F_H hFH).adjoint =
          weylOpHSymp n (h k) (hh k) F_H hFH) →
        ∀ (h1 : Integrable (moyalConvDeriv n 1 F_H F_a) volume),
        Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          |sympForm p.1 p.2| ^ 3 * ‖F_H p.1‖ * ‖F_a p.2‖) (volume.prod volume) →
        ∀ (E : ℝ),
          Tendsto (fun k =>
            ‖(weylOpHSymp n (h k) (hh k) F_H hFH - (E : ℂ) • 1) (ψ k)‖ / h k) atTop (𝓝 0) →
          Tendsto (fun k =>
            ⟪ψ k, weylOpHSymp n (h k) (hh k) (moyalConvDeriv n 1 F_H F_a) h1 (ψ k)⟫_ℂ)
            atTop (𝓝 0)) ∧
    (∀ (ψ : L2 (Rn n)) (E : ℝ),
      (∀ t : ℝ, mehlerOp n t ψ = Complex.exp (-Complex.I * ((E * t : ℝ) : ℂ)) • ψ) →
      ∀ (a : Rn n × Rn n → ℂ), Integrable a volume → ∀ t : ℝ,
        ∫ z, a (hamFlow n (harmOscCl n) t z) * wignerTransform ψ ψ z =
          ∫ z, a z * wignerTransform ψ ψ z) :=
  ⟨fun {_ _ _ _ _} hsa {_} hh E ψ t => norm_unitaryExp_sub_phase_le hsa hh E ψ t,
   fun μ p E hi hz => measure_support_energy_shell μ p E hi hz,
   fun {_ _} hh0 {_ _} hM F_H F_a hFH hFa hsa h1 h3 E hq =>
     defectMeasure_poisson_invariance hh0 hM F_H F_a hFH hFa hsa h1 h3 E hq,
   fun ψ E heig a ha t => harmOsc_eigenstate_wigner_rotation_invariant n ψ E heig a ha t⟩

end BotgeQuantum3Lean.Magnetic
