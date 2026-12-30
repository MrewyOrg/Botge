/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Scattering.MourreCommutator
public import BotgeQuantum2Lean.Core.StoneFormula

/-!
# Mourre limiting absorption principle and Stone absolute continuity

Formalizes the Mourre differential inequality integrating-factor bound, Stone's-formula absolute
continuity from a uniform weighted resolvent bound, and the Lecture 3 capstone
`thm_mourre_virial_lap` (`thm:q3-mourre-virial-lap`):

* `mourre_lap_uniform_bound`: any function `M : ℝ → ℝ` satisfying the Mourre differential
  inequality `M'(ε) ≥ -C₁ ε^{-1/2} M(ε) - C₂ ε^{-1/2}` on `(0, 1]` is uniformly bounded by
  `exp(2 C₁) * (M(1) + 2 C₂)`.
* `spectralMeasure_le_of_uniform_resolvent_bound`: a uniform bound
  `Im ⟪W φ, R_H(t + i ε) (W φ)⟫ ≤ M * ‖φ‖²` on `(a, b) × (0, 1]` implies
  `μ_{W φ}((c, d)) + ½ μ_{W φ}({c}) + ½ μ_{W φ}({d}) ≤ (M / π) * ‖φ‖² * (d - c)` and
  `μ_{W φ}({t}) = 0` for all `t ∈ (a, b)` via `StoneFormula.stones_formula_interval`.
* `thm_mourre_virial_lap`: Lecture 3 virial + Mourre + LAP capstone (`thm:q3-mourre-virial-lap`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

universe u

section LimitingAbsorption

/-- **Mourre differential inequality integrating-factor bound**: if `M : ℝ → ℝ` is continuous on
`Ioc 0 1`, differentiable on `Ioo 0 1`, and satisfies
`-C₁ / √ε * M ε - C₂ / √ε ≤ deriv M ε` for every `ε ∈ Ioo 0 1` (with `0 ≤ C₁`, `0 ≤ C₂`), then
`M ε ≤ exp(2 C₁) * (M 1 + 2 C₂)` for every `ε ∈ Ioc 0 1`. -/
theorem mourre_lap_uniform_bound {M : ℝ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcont : ContinuousOn M (Ioc 0 1))
    (hnn : ∀ ε ∈ Ioc 0 1, 0 ≤ M ε)
    (hdiff : ∀ ε ∈ Ioo 0 1, DifferentiableAt ℝ M ε)
    (hode : ∀ ε ∈ Ioo 0 1, -C₁ / Real.sqrt ε * M ε - C₂ / Real.sqrt ε ≤ deriv M ε)
    {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    M ε ≤ Real.exp (2 * C₁) * (M 1 + 2 * C₂) := by
  let h : ℝ → ℝ := fun s =>
    Real.exp (2 * C₁ * Real.sqrt s) * M s + 2 * C₂ * Real.exp (2 * C₁) * Real.sqrt s
  have hh_cont : ContinuousOn h (Ioc 0 1) :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn).mul
      hcont).add (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hh_mono : MonotoneOn h (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hh_cont ?_ ?_
    · intro s hs
      have hs' : s ∈ Ioo 0 1 := by simpa [interior_Ioc] using hs
      have hsq : DifferentiableAt ℝ Real.sqrt s :=
        Real.hasDerivAt_sqrt hs'.1.ne' |>.differentiableAt
      exact (((Real.hasDerivAt_exp _).comp s (hsq.hasDerivAt.const_mul (2 * C₁))).differentiableAt
        |>.mul (hdiff s hs')).add (hsq.const_mul (2 * C₂ * Real.exp (2 * C₁)))
        |>.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 1 := by simpa [interior_Ioc] using hs
      have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs'.1
      have hsq_le : Real.sqrt s ≤ 1 := by
        calc Real.sqrt s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs'.2.le
          _ = 1 := Real.sqrt_one
      have hdsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s :=
        Real.hasDerivAt_sqrt hs'.1.ne'
      have hd1 : HasDerivAt (fun x => Real.exp (2 * C₁ * Real.sqrt x))
          (Real.exp (2 * C₁ * Real.sqrt s) * (C₁ / Real.sqrt s)) s := by
        refine ((Real.hasDerivAt_exp _).comp s (hdsq.const_mul (2 * C₁))).congr_deriv ?_
        field_simp [hsq_pos.ne']
      have hd_h : HasDerivAt h
          (Real.exp (2 * C₁ * Real.sqrt s) * (deriv M s + C₁ / Real.sqrt s * M s) +
            C₂ / Real.sqrt s * Real.exp (2 * C₁)) s := by
        refine ((hd1.mul (hdiff s hs').hasDerivAt).add
          (hdsq.const_mul (2 * C₂ * Real.exp (2 * C₁)))).congr_deriv ?_
        field_simp [hsq_pos.ne']; ring
      rw [hd_h.deriv]
      have h1 : -C₂ / Real.sqrt s ≤ deriv M s + C₁ / Real.sqrt s * M s := by
        have ho := hode s hs'
        have hneg1 : -C₁ / Real.sqrt s * M s = -(C₁ / Real.sqrt s * M s) := by ring
        have hneg2 : -C₂ / Real.sqrt s = -(C₂ / Real.sqrt s) := by ring
        rw [hneg1] at ho; rw [hneg2]
        linarith
      have hexp_le : Real.exp (2 * C₁ * Real.sqrt s) ≤ Real.exp (2 * C₁) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hterm : -(Real.exp (2 * C₁) * (C₂ / Real.sqrt s)) ≤
          Real.exp (2 * C₁ * Real.sqrt s) * (deriv M s + C₁ / Real.sqrt s * M s) := by
        calc -(Real.exp (2 * C₁) * (C₂ / Real.sqrt s))
            ≤ -(Real.exp (2 * C₁ * Real.sqrt s) * (C₂ / Real.sqrt s)) :=
              neg_le_neg (mul_le_mul_of_nonneg_right hexp_le (by positivity))
          _ = Real.exp (2 * C₁ * Real.sqrt s) * (-C₂ / Real.sqrt s) := by ring
          _ ≤ Real.exp (2 * C₁ * Real.sqrt s) * (deriv M s + C₁ / Real.sqrt s * M s) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      linarith
  have hle : h ε ≤ h 1 := hh_mono hε ⟨zero_lt_one, le_rfl⟩ hε.2
  have hh1 : h 1 = Real.exp (2 * C₁) * (M 1 + 2 * C₂) := by
    dsimp only [h]; rw [Real.sqrt_one, mul_one, mul_one]; ring_nf
  have hge : M ε ≤ Real.exp (2 * C₁ * Real.sqrt ε) * M ε := by
    have he1 : 1 ≤ Real.exp (2 * C₁ * Real.sqrt ε) := Real.one_le_exp (by positivity)
    nlinarith [hnn ε hε]
  have htail_nn : 0 ≤ 2 * C₂ * Real.exp (2 * C₁) * Real.sqrt ε := by positivity
  dsimp only [h] at hle; linarith [hh1]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Stone's-formula absolute continuity bound**: a uniform bound on the imaginary part of the
weighted resolvent over `(a, b) × (0, 1]` yields a linear Lebesgue-density bound on the spectral
measure `μ_{W φ}` over every subinterval `(c, d) ⊆ (a, b)` and forces all atoms in `(a, b)` to
vanish. -/
theorem spectralMeasure_le_of_uniform_resolvent_bound
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (W : H →L[ℂ] H) (φ : H)
    {a b M : ℝ} (hM : 0 ≤ M)
    (hlap : ∀ t ∈ Ioo a b, ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ 1 →
      (⟪W φ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) (W φ)⟫_ℂ).im ≤
        M * ‖φ‖ ^ 2) :
    (∀ {c d : ℝ}, a ≤ c → c < d → d ≤ b →
      (spectralMeasure A hA (W φ) (Ioo c d)).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {c}).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {d}).toReal ≤
        (M / Real.pi) * ‖φ‖ ^ 2 * (d - c)) ∧
    (∀ t ∈ Ioo a b, spectralMeasure A hA (W φ) {t} = 0) := by
  have hsub : ∀ {c d : ℝ}, a ≤ c → c < d → d ≤ b →
      (spectralMeasure A hA (W φ) (Ioo c d)).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {c}).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {d}).toReal ≤
        (M / Real.pi) * ‖φ‖ ^ 2 * (d - c) := by
    intro c d hac hcd hdb
    have hstone := stones_formula_interval A hA (W φ) hcd
    refine le_of_tendsto hstone ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)]
      with ε hε hε1
    change 0 < ε at hε
    change ε ≤ 1 at hε1
    rw [dite_eq_left hε]
    have hcont : Continuous (fun t : ℝ =>
        (⟪W φ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne'])
          (W φ)⟫_ℂ).im) := by
      simp_rw [inner_resolvent_im_eq_poisson A hA (W φ) _ ε hε]
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => ε⁻¹) ?_ ?_ (integrable_const _) ?_
      · exact fun t => (continuous_const.div (by fun_prop) fun _ => by
          positivity).aestronglyMeasurable
      · exact fun t => Eventually.of_forall fun lam => by
          rw [Real.norm_of_nonneg (by positivity)]
          calc ε / ((lam - t) ^ 2 + ε ^ 2)
              ≤ ε / ε ^ 2 := div_le_div_of_nonneg_left hε.le (by positivity)
                (by linarith [sq_nonneg (lam - t)])
            _ = ε⁻¹ := by field_simp [hε.ne']
      · exact Eventually.of_forall fun lam =>
          continuous_const.div (by fun_prop) fun _ => by positivity
    have hbd_int : ∫ t in Ioo c d,
        (⟪W φ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne'])
          (W φ)⟫_ℂ).im ≤ ∫ _ in Ioo c d, M * ‖φ‖ ^ 2 :=
      integral_mono_ae
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hlap t ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩ ε hε hε1)
    calc Real.pi⁻¹ * ∫ t in Ioo c d,
          (⟪W φ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne'])
            (W φ)⟫_ℂ).im
        ≤ Real.pi⁻¹ * ∫ _ in Ioo c d, M * ‖φ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbd_int (inv_pos.mpr Real.pi_pos).le
      _ = Real.pi⁻¹ * ((M * ‖φ‖ ^ 2) * (d - c)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hcd.le]; ring
      _ = (M / Real.pi) * ‖φ‖ ^ 2 * (d - c) := by ring
  refine ⟨hsub, fun t ht => ?_⟩
  have hle : (spectralMeasure A hA (W φ) {t}).toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set δ : ℝ := min (min (t - a) (b - t)) (η / (2 * ((M / Real.pi) * ‖φ‖ ^ 2 + 1)))
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by positivity)
    have h1 := hsub (c := t - δ) (d := t + δ)
      (by linarith [min_le_left (min (t - a) (b - t))
            (η / (2 * ((M / Real.pi) * ‖φ‖ ^ 2 + 1))),
        min_le_left (t - a) (b - t)])
      (by linarith)
      (by linarith [min_le_left (min (t - a) (b - t))
            (η / (2 * ((M / Real.pi) * ‖φ‖ ^ 2 + 1))),
        min_le_right (t - a) (b - t)])
    have hsing : (spectralMeasure A hA (W φ) {t}).toReal ≤
        (spectralMeasure A hA (W φ) (Ioo (t - δ) (t + δ))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (singleton_subset_iff.mpr
        ⟨by linarith, by linarith⟩))
    have hδ_bd : (M / Real.pi) * ‖φ‖ ^ 2 * (2 * δ) ≤ η := by
      have hd : δ ≤ η / (2 * ((M / Real.pi) * ‖φ‖ ^ 2 + 1)) := min_le_right _ _
      calc (M / Real.pi) * ‖φ‖ ^ 2 * (2 * δ)
          ≤ ((M / Real.pi) * ‖φ‖ ^ 2 + 1) * (2 * (η / (2 * ((M / Real.pi) * ‖φ‖ ^ 2 + 1)))) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = η := by
            field_simp [show (M / Real.pi) * ‖φ‖ ^ 2 + 1 ≠ 0 by positivity]
    linarith [ENNReal.toReal_nonneg (a := spectralMeasure A hA (W φ) {t - δ}),
      ENNReal.toReal_nonneg (a := spectralMeasure A hA (W φ) {t + δ})]
  have hzero : (spectralMeasure A hA (W φ) {t}).toReal = 0 :=
    le_antisymm hle ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top _ _)

/-- **Theorem 1.3 (`thm:q3-mourre-virial-lap`)**: bundles the abstract quantum virial theorem,
exact `L²(ℝⁿ)` dilation scaling of `-Δ`, Mourre finite eigenvalue multiplicity, concrete 3D
hydrogen virial ratios, the Mourre differential-inequality uniform bound, and Stone's-formula
absolute continuity. -/
theorem thm_mourre_virial_lap :
    (∀ (A : H →ₗ.[ℂ] H), IsSymmetric A → ∀ (D : UnitaryGroup H) (ψ : A.domain) (E : ℝ),
      A ψ = (E : ℂ) • ψ.1 →
      ∀ (hinv : ∀ θ : ℝ, D θ ψ.1 ∈ A.domain),
      (∃ v : H, HasDerivAt (fun θ : ℝ => D θ ψ.1) v 0) →
      ContinuousAt (fun θ : ℝ => A ⟨D θ ψ.1, hinv θ⟩) 0 →
      HasDerivAt (fun θ : ℝ => ⟪D θ ψ.1, A ⟨D θ ψ.1, hinv θ⟩⟫_ℂ) 0 0) ∧
    (∀ (n : ℕ) (θ : ℝ) (ψ : (freeLaplacian n).domain),
      ∃ hmem : dilationGroup n θ ψ.1 ∈ (freeLaplacian n).domain,
        dilationGroup n (-θ) (freeLaplacian n ⟨dilationGroup n θ ψ.1, hmem⟩) =
          ((Real.exp (2 * θ) : ℝ) : ℂ) • freeLaplacian n ψ) ∧
    (∀ (V : Submodule ℂ H) (B K : H →L[ℂ] H), IsCompactOperator K → ∀ {c : ℝ}, 0 < c →
      (∀ ψ ∈ V, (⟪ψ, B ψ⟫_ℂ).re = 0) →
      (∀ ψ ∈ V, c * ‖ψ‖ ^ 2 ≤ (⟪ψ, B ψ⟫_ℂ).re + (⟪ψ, K ψ⟫_ℂ).re) →
      FiniteDimensional ℂ V) ∧
    (∀ {Z : ℝ} (ψ : (freeLaplacian 3).domain) (E : ℝ),
      hydrogenHamiltonian Z ψ = (E : ℂ) • ψ.1 →
      2 * (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re +
        (⟪ψ.1, coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩⟫_ℂ).re = 0 →
      let T := (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re
      let V := (⟪ψ.1, coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩⟫_ℂ).re
      2 * T = -V ∧ T = -E * ‖ψ.1‖ ^ 2 ∧ V = 2 * E * ‖ψ.1‖ ^ 2 ∧ (ψ.1 ≠ 0 → E ≤ 0)) ∧
    (∀ {M : ℝ → ℝ} {C₁ C₂ : ℝ}, 0 ≤ C₁ → 0 ≤ C₂ →
      ContinuousOn M (Ioc 0 1) →
      (∀ ε ∈ Ioc 0 1, 0 ≤ M ε) →
      (∀ ε ∈ Ioo 0 1, DifferentiableAt ℝ M ε) →
      (∀ ε ∈ Ioo 0 1, -C₁ / Real.sqrt ε * M ε - C₂ / Real.sqrt ε ≤ deriv M ε) →
      ∀ {ε : ℝ}, ε ∈ Ioc 0 1 → M ε ≤ Real.exp (2 * C₁) * (M 1 + 2 * C₂)) ∧
    (∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (W : H →L[ℂ] H) (φ : H) {a b M : ℝ},
      0 ≤ M →
      (∀ t ∈ Ioo a b, ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ 1 →
        (⟪W φ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) (W φ)⟫_ℂ).im ≤
          M * ‖φ‖ ^ 2) →
      (∀ {c d : ℝ}, a ≤ c → c < d → d ≤ b →
        (spectralMeasure A hA (W φ) (Ioo c d)).toReal +
          (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {c}).toReal +
          (1 / 2 : ℝ) * (spectralMeasure A hA (W φ) {d}).toReal ≤
          (M / Real.pi) * ‖φ‖ ^ 2 * (d - c)) ∧
      (∀ t ∈ Ioo a b, spectralMeasure A hA (W φ) {t} = 0)) :=
  ⟨fun A hA D ψ E heig hinv hd hcont => virial_eigenstate_zero A hA D ψ E heig hinv hd hcont,
   fun n θ ψ => dilation_freeLaplacian_scaling n θ ψ,
   fun V B K hK _ hc hvir hm => mourre_finite_eigenvalue_multiplicity V B K hK hc hvir hm,
   fun ψ E heig hvir => hydrogen_virial_ratios ψ E heig hvir,
   fun hC₁ hC₂ hcont hnn hdiff hode _ hε =>
     mourre_lap_uniform_bound hC₁ hC₂ hcont hnn hdiff hode hε,
   fun A hA W φ _ _ _ hM hlap => spectralMeasure_le_of_uniform_resolvent_bound A hA W φ hM hlap⟩

end LimitingAbsorption

end BotgeQuantum3Lean.Scattering
