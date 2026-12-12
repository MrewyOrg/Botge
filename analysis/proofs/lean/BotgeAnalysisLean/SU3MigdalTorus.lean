/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3BesselPositivity

/-!
# Migdal Character Expansion on Torus `T²` and Cylinder (`thm:su3-migdal-torus`)

Proves:
1. Bessel's inequality on `T²`: `∑ r ∈ F, c_r(β)^2 ≤ z₁(2β)` and `L²` summability.
2. Exact genus-1 torus partition ratio `su3TorusRatio A β = ∑' r, u_r(β)^A` (from `χ(T²) = 0`)
   and genus-0 sphere comparison `su3SphereRatio A β = ∑' r, d_r^2 u_r(β)^A` (from `χ(S²) = 2`),
   plus rigorous even-area (`A = 2m`) Bessel-inequality truncation tail bounds.
3. Cylinder transfer-matrix eigenvalues `su3CylinderEig L p q β = u_{p,q}(β)^L` and mass gap
   `su3MassGap L β = L σ_{1,0}(β) > 0`.
4. `ℤ₃` Polyakov-loop slice vanishing for non-zero triality (`p + 2q % 3 ≠ 0`).
5. Exact `T²` fundamental Polyakov 2-point correlator and cylinder limit `T → ∞` extracting
   `u_{1,0}(β)^{L R} = exp(-m₁(L, β) R)`.
6. Exact Creutz ratio cancellation `χ(R, T) = σ_{p,q}(β)` and thermodynamic limit
   `su3TorusRatio A β → 1` as `A → ∞`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Bessel's Inequality on `T²` and `L²` Summability -/

private theorem su3WeylIntegral_const_mul' (c : ℂ) (f : ℝ → ℝ → ℂ) :
    su3WeylIntegral (fun θ₁ θ₂ => c * f θ₁ θ₂) = c * su3WeylIntegral f := by
  unfold su3WeylIntegral
  simp_rw [mul_left_comm ((su3VandermondeSq _ _ : ℂ)) c, intervalIntegral.integral_const_mul]
  ring

private theorem su3WeylIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ => f i p.1 p.2)) :
    su3WeylIntegral (fun θ₁ θ₂ => ∑ i ∈ s, f i θ₁ θ₂) =
      ∑ i ∈ s, su3WeylIntegral (f i) := by
  unfold su3WeylIntegral
  have hterm : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ =>
      (su3VandermondeSq p.1 p.2 : ℂ) * f i p.1 p.2) := fun i hi =>
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul (hf i hi)
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * ∑ i ∈ s, f i θ₁ θ₂) =
        ∑ i ∈ s, ∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂ := by
    intro θ₁
    simp_rw [Finset.mul_sum]
    exact intervalIntegral.integral_finsetSum (f := fun i θ₂ =>
      (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂) fun i hi =>
      ((hterm i hi).comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable
        _ _
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum (f := fun i θ₁ =>
      ∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) * f i θ₁ θ₂) fun i hi =>
    (continuous_intervalIntegral_pi (f := fun a b => (su3VandermondeSq a b : ℂ) * f i a b)
      (hterm i hi)).intervalIntegrable _ _, Finset.mul_sum]

private theorem su3WeylIntegral_add' (f g : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    su3WeylIntegral (fun θ₁ θ₂ => f θ₁ θ₂ + g θ₁ θ₂) =
      su3WeylIntegral f + su3WeylIntegral g := by
  let h : Bool → ℝ → ℝ → ℂ := fun b => if b then f else g
  have hh : ∀ b ∈ (Finset.univ : Finset Bool), Continuous (fun p : ℝ × ℝ => h b p.1 p.2) := by
    intro b _
    cases b <;> simpa [h] using (by assumption)
  have hsum := su3WeylIntegral_finset_sum' (Finset.univ : Finset Bool) h hh
  simpa [h, add_comm] using hsum

private theorem su3WeylIntegral_sub' (f g : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    su3WeylIntegral (fun θ₁ θ₂ => f θ₁ θ₂ - g θ₁ θ₂) =
      su3WeylIntegral f - su3WeylIntegral g := by
  have hneg : su3WeylIntegral (fun θ₁ θ₂ => -g θ₁ θ₂) = -su3WeylIntegral g := by
    have hfun : (fun θ₁ θ₂ => -g θ₁ θ₂) = fun θ₁ θ₂ => (-1 : ℂ) * g θ₁ θ₂ := by
      ext θ₁ θ₂; ring
    rw [hfun, su3WeylIntegral_const_mul', neg_one_mul]
  have hsub : (fun θ₁ θ₂ => f θ₁ θ₂ - g θ₁ θ₂) = fun θ₁ θ₂ => f θ₁ θ₂ + -g θ₁ θ₂ := by
    ext θ₁ θ₂; ring
  rw [hsub, su3WeylIntegral_add' f (fun θ₁ θ₂ => -g θ₁ θ₂) hf hg.neg, hneg, sub_eq_add_neg]

private theorem su3WeylIntegral_real_nonneg {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hnn : ∀ θ₁ θ₂ : ℝ, 0 ≤ f θ₁ θ₂) :
    0 ≤ (su3WeylIntegral (fun θ₁ θ₂ => (f θ₁ θ₂ : ℂ))).re := by
  unfold su3WeylIntegral
  have hinv : (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹) =
      (((6 * (2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  have hprod : (fun θ₁ θ₂ : ℝ => (su3VandermondeSq θ₁ θ₂ : ℂ) * (f θ₁ θ₂ : ℂ)) =
      fun θ₁ θ₂ : ℝ => ((su3VandermondeSq θ₁ θ₂ * f θ₁ θ₂ : ℝ) : ℂ) := by
    ext θ₁ θ₂; push_cast; rfl
  have hcont : Continuous (fun p : ℝ × ℝ => su3VandermondeSq p.1 p.2 * f p.1 p.2) :=
    continuous_su3VandermondeSq.mul hf
  have houter_int : IntervalIntegrable
      (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
        ((su3VandermondeSq θ₁ θ₂ * f θ₁ θ₂ : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    (continuous_intervalIntegral_pi
      (f := fun a b => ((su3VandermondeSq a b * f a b : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hcont)).intervalIntegrable _ _
  have hinner_int : ∀ θ₁ : ℝ, IntervalIntegrable
      (fun θ₂ : ℝ => ((su3VandermondeSq θ₁ θ₂ * f θ₁ θ₂ : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    fun θ₁ => ((Complex.continuous_ofReal.comp hcont).comp
      (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
  have hrw :
      (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          (su3VandermondeSq θ₁ θ₂ : ℂ) * (f θ₁ θ₂ : ℂ)) =
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          ((su3VandermondeSq θ₁ θ₂ * f θ₁ θ₂ : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    exact intervalIntegral.integral_congr fun θ₂ _ => congrFun (congrFun hprod θ₁) θ₂
  rw [hrw]
  rw [← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM houter_int]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine intervalIntegral.integral_nonneg hpi fun θ₁ _ => ?_
  rw [Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hinner_int θ₁)]
  refine intervalIntegral.integral_nonneg hpi fun θ₂ _ => ?_
  simp only [Complex.reCLM_apply, Complex.ofReal_re]
  exact mul_nonneg (su3VandermondeSq_nonneg θ₁ θ₂) (hnn θ₁ θ₂)

/-- Bessel's inequality on `SU(3)` character coefficients: `∑_{r ∈ F} c_r(β)² ≤ z₁(2β)`. -/
theorem su3_bessel_inequality (F : Finset (ℕ × ℕ)) (β : ℝ) :
    ∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 ≤ su3PlaqZ (2 * β) := by
  let E : ℝ → ℝ → ℂ := fun θ₁ θ₂ => Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)
  let S : ℝ → ℝ → ℂ := fun θ₁ θ₂ =>
    ∑ r ∈ F, (su3CharCoeff r.1 r.2 β : ℂ) * su3Char r.1 r.2 θ₁ θ₂
  have hE_cont : Continuous (fun p : ℝ × ℝ => E p.1 p.2) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_su3CosTrace))
  have hS_cont : Continuous (fun p : ℝ × ℝ => S p.1 p.2) :=
    continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_su3Char r.1 r.2)
  have hns_nn : 0 ≤ (su3WeylIntegral (fun θ₁ θ₂ =>
      (Complex.normSq (E θ₁ θ₂ - S θ₁ θ₂) : ℂ))).re :=
    su3WeylIntegral_real_nonneg
      (Complex.continuous_normSq.comp (hE_cont.sub hS_cont)) (fun _ _ => Complex.normSq_nonneg _)
  have hns_eq : (fun θ₁ θ₂ : ℝ => (Complex.normSq (E θ₁ θ₂ - S θ₁ θ₂) : ℂ)) =
      fun θ₁ θ₂ : ℝ =>
        E θ₁ θ₂ * E θ₁ θ₂ - E θ₁ θ₂ * star (S θ₁ θ₂) - S θ₁ θ₂ * E θ₁ θ₂ +
          S θ₁ θ₂ * star (S θ₁ θ₂) := by
    ext θ₁ θ₂
    have hE_star : star (E θ₁ θ₂) = E θ₁ θ₂ := by
      dsimp [E]
      rw [← Complex.exp_conj]
      congr 1
      simp only [Complex.conj_ofReal]
    rw [← Complex.mul_conj]
    simp only [← Complex.star_def]
    rw [star_sub, hE_star]
    ring
  have hEE : su3WeylIntegral (fun θ₁ θ₂ => E θ₁ θ₂ * E θ₁ θ₂) = (su3PlaqZ (2 * β) : ℂ) := by
    have heq : (fun θ₁ θ₂ : ℝ => E θ₁ θ₂ * E θ₁ θ₂) =
        fun θ₁ θ₂ : ℝ =>
          Complex.exp (((2 * β) / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 0 0 θ₁ θ₂) := by
      ext θ₁ θ₂
      dsimp [E]
      simp [su3Char_zero_zero, ← Complex.exp_add]
      congr 1
      ring
    rw [heq, su3Weyl_boltzmann_eq_barsCreutz 0 0 (2 * β)]
    rfl
  have hES : su3WeylIntegral (fun θ₁ θ₂ => E θ₁ θ₂ * star (S θ₁ θ₂)) =
      ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) := by
    have heq : (fun θ₁ θ₂ : ℝ => E θ₁ θ₂ * star (S θ₁ θ₂)) =
        fun θ₁ θ₂ : ℝ => ∑ r ∈ F,
          (su3CharCoeff r.1 r.2 β : ℂ) * (E θ₁ θ₂ * star (su3Char r.1 r.2 θ₁ θ₂)) := by
      ext θ₁ θ₂
      dsimp [S]
      simp only [← Complex.star_def]
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul, show star (su3CharCoeff r.1 r.2 β : ℂ) = (su3CharCoeff r.1 r.2 β : ℂ) by
        simp]
      ring
    have hc : ∀ r ∈ F, Continuous (fun p : ℝ × ℝ =>
        (su3CharCoeff r.1 r.2 β : ℂ) * (E p.1 p.2 * star (su3Char r.1 r.2 p.1 p.2))) :=
      fun r _ => continuous_const.mul (hE_cont.mul (Complex.continuous_conj.comp
        (continuous_su3Char r.1 r.2)))
    rw [heq, su3WeylIntegral_finset_sum' F _ hc]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [su3WeylIntegral_const_mul', su3Weyl_boltzmann_eq_barsCreutz r.1 r.2 β]
    push_cast
    ring
  have hSE : su3WeylIntegral (fun θ₁ θ₂ => S θ₁ θ₂ * E θ₁ θ₂) =
      ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) := by
    have heq : (fun θ₁ θ₂ : ℝ => S θ₁ θ₂ * E θ₁ θ₂) =
        fun θ₁ θ₂ : ℝ => ∑ r ∈ F,
          (su3CharCoeff r.1 r.2 β : ℂ) * (E θ₁ θ₂ * star (su3Char r.2 r.1 θ₁ θ₂)) := by
      ext θ₁ θ₂
      dsimp [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [← Complex.star_def]
      rw [su3Char_conj_symm r.2 r.1 θ₁ θ₂]
      ring
    have hc : ∀ r ∈ F, Continuous (fun p : ℝ × ℝ =>
        (su3CharCoeff r.1 r.2 β : ℂ) * (E p.1 p.2 * star (su3Char r.2 r.1 p.1 p.2))) :=
      fun r _ => continuous_const.mul (hE_cont.mul (Complex.continuous_conj.comp
        (continuous_su3Char r.2 r.1)))
    rw [heq, su3WeylIntegral_finset_sum' F _ hc]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [su3WeylIntegral_const_mul', su3Weyl_boltzmann_eq_barsCreutz r.2 r.1 β,
      su3CharCoeff_conj r.2 r.1 β]
    push_cast
    ring
  have hSS : su3WeylIntegral (fun θ₁ θ₂ => S θ₁ θ₂ * star (S θ₁ θ₂)) =
      ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) := by
    have heq : (fun θ₁ θ₂ : ℝ => S θ₁ θ₂ * star (S θ₁ θ₂)) =
        fun θ₁ θ₂ : ℝ => ∑ r ∈ F, ∑ s ∈ F,
          ((su3CharCoeff r.1 r.2 β : ℂ) * (su3CharCoeff s.1 s.2 β : ℂ)) *
            (star (su3Char s.1 s.2 θ₁ θ₂) * su3Char r.1 r.2 θ₁ θ₂) := by
      ext θ₁ θ₂
      dsimp [S]
      simp only [← Complex.star_def]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul, show star (su3CharCoeff s.1 s.2 β : ℂ) = (su3CharCoeff s.1 s.2 β : ℂ) by
        simp]
      ring
    have hc_in : ∀ r s : ℕ × ℕ, Continuous (fun p : ℝ × ℝ =>
        ((su3CharCoeff r.1 r.2 β : ℂ) * (su3CharCoeff s.1 s.2 β : ℂ)) *
          (star (su3Char s.1 s.2 p.1 p.2) * su3Char r.1 r.2 p.1 p.2)) :=
      fun r s => continuous_const.mul ((Complex.continuous_conj.comp
        (continuous_su3Char s.1 s.2)).mul (continuous_su3Char r.1 r.2))
    rw [heq, su3WeylIntegral_finset_sum' F _ fun r _ =>
      continuous_finsetSum _ fun s _ => hc_in r s]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [su3WeylIntegral_finset_sum' F _ fun s _ => hc_in r s]
    have horth : ∀ s ∈ F,
        su3WeylIntegral (fun θ₁ θ₂ =>
            ((su3CharCoeff r.1 r.2 β : ℂ) * (su3CharCoeff s.1 s.2 β : ℂ)) *
              (star (su3Char s.1 s.2 θ₁ θ₂) * su3Char r.1 r.2 θ₁ θ₂)) =
          if s = r then ((su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) else 0 := by
      intro s _
      rw [su3WeylIntegral_const_mul', su3Weyl_orthonormal s.1 s.2 r.1 r.2]
      by_cases hsr : s = r
      · subst hsr
        simp [sq]
      · have hne : ¬(s.1 = r.1 ∧ s.2 = r.2) := fun h => hsr (Prod.ext h.1 h.2)
        simp [hsr, hne]
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq']
    simp [hr]
  have hc_EE : Continuous (fun p : ℝ × ℝ => E p.1 p.2 * E p.1 p.2) := hE_cont.mul hE_cont
  have hc_ES : Continuous (fun p : ℝ × ℝ => E p.1 p.2 * star (S p.1 p.2)) :=
    hE_cont.mul (Complex.continuous_conj.comp hS_cont)
  have hc_SE : Continuous (fun p : ℝ × ℝ => S p.1 p.2 * E p.1 p.2) := hS_cont.mul hE_cont
  have hc_SS : Continuous (fun p : ℝ × ℝ => S p.1 p.2 * star (S p.1 p.2)) :=
    hS_cont.mul (Complex.continuous_conj.comp hS_cont)
  rw [hns_eq,
    su3WeylIntegral_add' _ _ ((hc_EE.sub hc_ES).sub hc_SE) hc_SS,
    su3WeylIntegral_sub' _ _ (hc_EE.sub hc_ES) hc_SE,
    su3WeylIntegral_sub' _ _ hc_EE hc_ES,
    hEE, hES, hSE, hSS] at hns_nn
  have hsimp :
      (((su3PlaqZ (2 * β) : ℂ) - ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) -
          ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ) +
          ((∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 : ℝ) : ℂ)).re) =
        su3PlaqZ (2 * β) - ∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 := by
    rw [Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    ring
  rw [hsimp] at hns_nn
  linarith

theorem summable_su3CharCoeff_sq (β : ℝ) :
    Summable (fun r : ℕ × ℕ => su3CharCoeff r.1 r.2 β ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) fun F => su3_bessel_inequality F β

/-! ### Torus Partition Function (`χ(T²) = 0`) vs Sphere Comparison (`χ(S²) = 2`) -/

/-- Normalized genus-1 torus partition ratio `Z_{T²}(A, β) / z₁(β)^A = ∑' r, u_r(β)^A`. -/
noncomputable def su3TorusRatio (A : ℕ) (β : ℝ) : ℝ :=
  ∑' r : ℕ × ℕ, su3CharRatio r.1 r.2 β ^ A

/-- Exact genus-1 torus partition function `Z_{T²}(A, β) = z₁(β)^A · su3TorusRatio A β`. -/
noncomputable def su3TorusZ (A : ℕ) (β : ℝ) : ℝ :=
  su3PlaqZ β ^ A * su3TorusRatio A β

/-- Genus-0 sphere partition ratio comparison `Z_{S²}(A, β) / z₁(β)^A = ∑' r, d_r^2 u_r(β)^A`. -/
noncomputable def su3SphereRatio (A : ℕ) (β : ℝ) : ℝ :=
  ∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A

private theorem su3CharRatio_le_one (p q : ℕ) (β : ℝ) : su3CharRatio p q β ≤ 1 := by
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩
    simp
  · have hne : p ≠ 0 ∨ q ≠ 0 := by tauto
    exact (su3CharRatio_lt_one hne β).le

theorem summable_su3SphereTerm {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ : 0 < β) :
    Summable (fun r : ℕ × ℕ => (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A) := by
  have hz : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  have hM : Summable fun r : ℕ × ℕ => su3CharCoeff r.1 r.2 β ^ 2 / su3PlaqZ β ^ 2 :=
    (summable_su3CharCoeff_sq β).div_const _
  refine Summable.of_nonneg_of_le
    (fun r => mul_nonneg (sq_nonneg _) (pow_nonneg (su3CharRatio_pos hβ).le _))
    (fun r => ?_) hM
  have hu0 : 0 ≤ su3CharRatio r.1 r.2 β := (su3CharRatio_pos hβ).le
  have hu1 : su3CharRatio r.1 r.2 β ≤ 1 := su3CharRatio_le_one r.1 r.2 β
  have hpow : su3CharRatio r.1 r.2 β ^ A ≤ su3CharRatio r.1 r.2 β ^ 2 := by
    have hsplit : A = 2 + (A - 2) := by omega
    rw [hsplit, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hu0 hu1)
  have hdim_sq : (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ 2 =
      su3CharCoeff r.1 r.2 β ^ 2 / su3PlaqZ β ^ 2 := by
    unfold su3CharRatio
    have hd : (irrepDim r.1 r.2 : ℝ) ≠ 0 := by exact_mod_cast (irrepDim_pos r.1 r.2).ne'
    rw [div_pow, mul_pow]
    field_simp [hd, hz]
  calc
    (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A
        ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = su3CharCoeff r.1 r.2 β ^ 2 / su3PlaqZ β ^ 2 := hdim_sq

theorem summable_su3TorusTerm {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ : 0 < β) :
    Summable (fun r : ℕ × ℕ => su3CharRatio r.1 r.2 β ^ A) := by
  refine Summable.of_nonneg_of_le
    (fun r => pow_nonneg (su3CharRatio_pos hβ).le _) (fun r => ?_)
    (summable_su3SphereTerm hA hβ)
  have hd : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
  have hd2 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by nlinarith
  simpa using mul_le_mul_of_nonneg_right hd2 (pow_nonneg (su3CharRatio_pos hβ).le A)

theorem su3TorusZ_eq_tsum {A : ℕ} (β : ℝ) :
    su3TorusZ A β = ∑' r : ℕ × ℕ, (su3CharCoeff r.1 r.2 β / (irrepDim r.1 r.2 : ℝ)) ^ A := by
  unfold su3TorusZ su3TorusRatio
  rw [← tsum_mul_left]
  refine tsum_congr fun r => ?_
  unfold su3CharRatio
  have hd : (irrepDim r.1 r.2 : ℝ) ≠ 0 := by exact_mod_cast (irrepDim_pos r.1 r.2).ne'
  have hz : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  rw [← mul_pow]
  congr 1
  field_simp [hd, hz]

theorem su3_bessel_complement_bound (F : Finset (ℕ × ℕ)) (β : ℝ) :
    0 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 ∧
      ∑' r : {r : ℕ × ℕ // r ∉ F}, (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 ≤
        su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
          ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 := by
  have hz : 0 < su3PlaqZ β ^ 2 := sq_pos_of_pos (su3PlaqZ_pos β)
  have hb0 := su3_bessel_inequality F β
  have hnonneg :
      0 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 := by
    have hsum_eq : ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 =
        (∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2) / su3PlaqZ β ^ 2 := by
      simp_rw [div_pow, Finset.sum_div]
    rw [hsum_eq, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hb0) hz.le
  refine ⟨hnonneg, ?_⟩
  let g : {r : ℕ × ℕ // r ∉ F} → ℝ := fun r => (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2
  have hs_g : Summable g := by
    have hs_all : Summable (fun r : ℕ × ℕ => (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) := by
      have h1 := (summable_su3CharCoeff_sq β).div_const (su3PlaqZ β ^ 2)
      refine h1.congr fun r => ?_
      rw [div_pow]
    exact hs_all.subtype (fun r => r ∉ F)
  have hfin : ∀ G : Finset {r : ℕ × ℕ // r ∉ F},
      ∑ r ∈ G, g r ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 := by
    intro G
    let G' : Finset (ℕ × ℕ) := G.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint F G' := by
      rw [Finset.disjoint_left]
      intro x hxF hxG
      rw [Finset.mem_map] at hxG
      rcases hxG with ⟨y, _, rfl⟩
      exact y.2 hxF
    have hb := su3_bessel_inequality (F ∪ G') β
    rw [Finset.sum_union hdisj] at hb
    have hb_div : (∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 +
        ∑ r ∈ G', su3CharCoeff r.1 r.2 β ^ 2) / su3PlaqZ β ^ 2 ≤
        su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 :=
      div_le_div_of_nonneg_right hb hz.le
    have hF_eq : ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 =
        (∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2) / su3PlaqZ β ^ 2 := by
      simp_rw [div_pow, Finset.sum_div]
    have hG_eq : ∑ r ∈ G, g r = (∑ r ∈ G', su3CharCoeff r.1 r.2 β ^ 2) / su3PlaqZ β ^ 2 := by
      dsimp [g, G']
      rw [Finset.sum_map]
      simp_rw [div_pow, Finset.sum_div]
      rfl
    rw [hG_eq, hF_eq]
    rw [add_div] at hb_div
    linarith
  exact le_of_tendsto hs_g.hasSum (Filter.eventually_atTop.mpr ⟨∅, fun G _ => hfin G⟩)

theorem su3TorusRatio_split {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ : 0 < β) (F : Finset (ℕ × ℕ)) :
    su3TorusRatio A β =
      (∑ r ∈ F, su3CharRatio r.1 r.2 β ^ A) +
        ∑' r : {r : ℕ × ℕ // r ∉ F}, su3CharRatio r.1.1 r.1.2 β ^ A := by
  unfold su3TorusRatio
  have hs := summable_su3TorusTerm hA hβ
  have hsp := (hs.tsum_subtype_add_tsum_subtype_compl (F : Set (ℕ × ℕ))).symm
  rw [hsp]
  congr 1
  symm
  exact (Finset.tsum_subtype F (fun r => su3CharRatio r.1 r.2 β ^ A)).symm

theorem su3Torus_tail_bound {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (F : Finset (ℕ × ℕ)) (d_min : ℕ) (hd_pos : 0 < d_min)
    (hd : ∀ r : ℕ × ℕ, r ∉ F → d_min ≤ irrepDim r.1 r.2) :
    let R_F := su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2
    ∑' r : {r : ℕ × ℕ // r ∉ F}, su3CharRatio r.1.1 r.1.2 β ^ (2 * m) ≤
      (R_F / (d_min : ℝ) ^ 2) ^ m := by
  intro R_F
  obtain ⟨hRF_nn, htail_RF⟩ := su3_bessel_complement_bound F β
  change 0 ≤ R_F at hRF_nn
  change ∑' r : {r : ℕ × ℕ // r ∉ F}, (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 ≤ R_F
    at htail_RF
  have hd_minR : (0 : ℝ) < (d_min : ℝ) := by exact_mod_cast hd_pos
  have hd_min2 : (0 : ℝ) < (d_min : ℝ) ^ 2 := sq_pos_of_pos hd_minR
  have hsingle : ∀ r : {r : ℕ × ℕ // r ∉ F},
      su3CharRatio r.1.1 r.1.2 β ^ 2 ≤ R_F / (d_min : ℝ) ^ 2 := by
    intro r
    have hcomp := (su3_bessel_inequality (insert r.1 F) β)
    rw [Finset.sum_insert r.2] at hcomp
    have hdiv : su3CharCoeff r.1.1 r.1.2 β ^ 2 / su3PlaqZ β ^ 2 +
        ∑ s ∈ F, su3CharCoeff s.1 s.2 β ^ 2 / su3PlaqZ β ^ 2 ≤
        su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 := by
      have hz2 : 0 < su3PlaqZ β ^ 2 := sq_pos_of_pos (su3PlaqZ_pos β)
      rw [← Finset.sum_div, ← add_div]
      exact div_le_div_of_nonneg_right hcomp hz2.le
    have hc_le : (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 ≤ R_F := by
      dsimp [R_F]
      simp_rw [div_pow] at hdiv ⊢
      linarith
    have hdim_le : (d_min : ℝ) ^ 2 ≤ (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 := by
      have h1 : (d_min : ℝ) ≤ (irrepDim r.1.1 r.1.2 : ℝ) := by exact_mod_cast hd r.1 r.2
      nlinarith
    have hrat : (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 =
        (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
      unfold su3CharRatio
      have hdim_ne : (irrepDim r.1.1 r.1.2 : ℝ) ≠ 0 :=
        by exact_mod_cast (irrepDim_pos r.1.1 r.1.2).ne'
      have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
      rw [div_pow, div_pow, mul_pow]
      field_simp [hdim_ne, hz_ne]
    have hmul_le : (d_min : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 ≤ R_F := by
      calc
        (d_min : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2
            ≤ (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 :=
              mul_le_mul_of_nonneg_right hdim_le (sq_nonneg _)
        _ = (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := hrat
        _ ≤ R_F := hc_le
    exact (le_div_iff₀' hd_min2).mpr hmul_le
  have hterm_le : ∀ r : {r : ℕ × ℕ // r ∉ F},
      su3CharRatio r.1.1 r.1.2 β ^ (2 * m) ≤
        ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2) *
          (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
    intro r
    have hsplit : 2 * m = 2 + 2 * (m - 1) := by omega
    have hu2_nn : 0 ≤ su3CharRatio r.1.1 r.1.2 β ^ 2 := sq_nonneg _
    have hpow : (su3CharRatio r.1.1 r.1.2 β ^ 2) ^ (m - 1) ≤
        (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) :=
      pow_le_pow_left₀ hu2_nn (hsingle r) (m - 1)
    have hu2_le : su3CharRatio r.1.1 r.1.2 β ^ 2 ≤
        (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 / (d_min : ℝ) ^ 2 := by
      have hdim_le : (d_min : ℝ) ^ 2 ≤ (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 := by
        have h1 : (d_min : ℝ) ≤ (irrepDim r.1.1 r.1.2 : ℝ) := by exact_mod_cast hd r.1 r.2
        nlinarith
      have hrat : (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 =
          (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
        unfold su3CharRatio
        have hdim_ne : (irrepDim r.1.1 r.1.2 : ℝ) ≠ 0 :=
          by exact_mod_cast (irrepDim_pos r.1.1 r.1.2).ne'
        have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
        rw [div_pow, div_pow, mul_pow]
        field_simp [hdim_ne, hz_ne]
      refine (le_div_iff₀' hd_min2).mpr ?_
      rw [← hrat]
      exact mul_le_mul_of_nonneg_right hdim_le hu2_nn
    calc
      su3CharRatio r.1.1 r.1.2 β ^ (2 * m)
          = su3CharRatio r.1.1 r.1.2 β ^ 2 * (su3CharRatio r.1.1 r.1.2 β ^ 2) ^ (m - 1) := by
            rw [hsplit, pow_add, pow_mul]
      _ ≤ ((su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 / (d_min : ℝ) ^ 2) *
            (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) :=
          mul_le_mul hu2_le hpow (pow_nonneg hu2_nn _) (by positivity)
      _ = ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2) *
            (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by ring
  have hs_lhs : Summable (fun r : {r : ℕ × ℕ // r ∉ F} => su3CharRatio r.1.1 r.1.2 β ^ (2 * m)) :=
    (summable_su3TorusTerm (by omega : 2 ≤ 2 * m) hβ).subtype (fun r => r ∉ F)
  have hs_sq : Summable (fun r : {r : ℕ × ℕ // r ∉ F} =>
      (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2) := by
    have hs_all : Summable (fun r : ℕ × ℕ => (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) := by
      refine ((summable_su3CharCoeff_sq β).div_const (su3PlaqZ β ^ 2)).congr fun r => ?_
      rw [div_pow]
    exact hs_all.subtype (fun r => r ∉ F)
  have hs_rhs := hs_sq.mul_left ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2)
  calc
    ∑' r : {r : ℕ × ℕ // r ∉ F}, su3CharRatio r.1.1 r.1.2 β ^ (2 * m)
        ≤ ∑' r : {r : ℕ × ℕ // r ∉ F},
            ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2) *
              (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 :=
          hs_lhs.tsum_le_tsum hterm_le hs_rhs
    _ = ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2) *
          ∑' r : {r : ℕ × ℕ // r ∉ F}, (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 :=
          tsum_mul_left
    _ ≤ ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1) / (d_min : ℝ) ^ 2) * R_F :=
          mul_le_mul_of_nonneg_left htail_RF (by positivity)
    _ = (R_F / (d_min : ℝ) ^ 2) ^ m := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm1, pow_succ]
          ring

theorem su3Sphere_tail_bound {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (F : Finset (ℕ × ℕ)) (d_min : ℕ) (hd_pos : 0 < d_min)
    (hd : ∀ r : ℕ × ℕ, r ∉ F → d_min ≤ irrepDim r.1 r.2) :
    let R_F := su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2
    ∑' r : {r : ℕ × ℕ // r ∉ F},
        (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ (2 * m) ≤
      (d_min : ℝ) ^ 2 * (R_F / (d_min : ℝ) ^ 2) ^ m := by
  intro R_F
  obtain ⟨hRF_nn, htail_RF⟩ := su3_bessel_complement_bound F β
  change 0 ≤ R_F at hRF_nn
  change ∑' r : {r : ℕ × ℕ // r ∉ F}, (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 ≤ R_F
    at htail_RF
  have hd_minR : (0 : ℝ) < (d_min : ℝ) := by exact_mod_cast hd_pos
  have hd_min2 : (0 : ℝ) < (d_min : ℝ) ^ 2 := sq_pos_of_pos hd_minR
  have hsingle : ∀ r : {r : ℕ × ℕ // r ∉ F},
      su3CharRatio r.1.1 r.1.2 β ^ 2 ≤ R_F / (d_min : ℝ) ^ 2 := by
    intro r
    have hcomp := (su3_bessel_inequality (insert r.1 F) β)
    rw [Finset.sum_insert r.2] at hcomp
    have hdiv : su3CharCoeff r.1.1 r.1.2 β ^ 2 / su3PlaqZ β ^ 2 +
        ∑ s ∈ F, su3CharCoeff s.1 s.2 β ^ 2 / su3PlaqZ β ^ 2 ≤
        su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 := by
      have hz2 : 0 < su3PlaqZ β ^ 2 := sq_pos_of_pos (su3PlaqZ_pos β)
      rw [← Finset.sum_div, ← add_div]
      exact div_le_div_of_nonneg_right hcomp hz2.le
    have hc_le : (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 ≤ R_F := by
      dsimp [R_F]
      simp_rw [div_pow] at hdiv ⊢
      linarith
    have hdim_le : (d_min : ℝ) ^ 2 ≤ (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 := by
      have h1 : (d_min : ℝ) ≤ (irrepDim r.1.1 r.1.2 : ℝ) := by exact_mod_cast hd r.1 r.2
      nlinarith
    have hrat : (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 =
        (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
      unfold su3CharRatio
      have hdim_ne : (irrepDim r.1.1 r.1.2 : ℝ) ≠ 0 :=
        by exact_mod_cast (irrepDim_pos r.1.1 r.1.2).ne'
      have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
      rw [div_pow, div_pow, mul_pow]
      field_simp [hdim_ne, hz_ne]
    exact (le_div_iff₀' hd_min2).mpr (by
      calc (d_min : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2
          ≤ (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 :=
            mul_le_mul_of_nonneg_right hdim_le (sq_nonneg _)
        _ ≤ R_F := hrat ▸ hc_le)
  have hterm_le : ∀ r : {r : ℕ × ℕ // r ∉ F},
      (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ (2 * m) ≤
        (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) *
          (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
    intro r
    have hsplit : 2 * m = 2 + 2 * (m - 1) := by omega
    have hu2_nn : 0 ≤ su3CharRatio r.1.1 r.1.2 β ^ 2 := sq_nonneg _
    have hpow : (su3CharRatio r.1.1 r.1.2 β ^ 2) ^ (m - 1) ≤
        (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) :=
      pow_le_pow_left₀ hu2_nn (hsingle r) (m - 1)
    have hrat : (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2 =
        (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by
      unfold su3CharRatio
      have hdim_ne : (irrepDim r.1.1 r.1.2 : ℝ) ≠ 0 :=
        by exact_mod_cast (irrepDim_pos r.1.1 r.1.2).ne'
      have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
      rw [div_pow, div_pow, mul_pow]
      field_simp [hdim_ne, hz_ne]
    calc
      (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ (2 * m)
          = ((irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ 2) *
              (su3CharRatio r.1.1 r.1.2 β ^ 2) ^ (m - 1) := by
            rw [hsplit, pow_add, pow_mul]; ring
      _ ≤ (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 * (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) := by
            rw [hrat]
            exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) *
            (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 := by ring
  have hs_lhs : Summable (fun r : {r : ℕ × ℕ // r ∉ F} =>
      (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ (2 * m)) :=
    (summable_su3SphereTerm (by omega : 2 ≤ 2 * m) hβ).subtype (fun r => r ∉ F)
  have hs_sq : Summable (fun r : {r : ℕ × ℕ // r ∉ F} =>
      (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2) := by
    have hs_all : Summable (fun r : ℕ × ℕ => (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) := by
      refine ((summable_su3CharCoeff_sq β).div_const (su3PlaqZ β ^ 2)).congr fun r => ?_
      rw [div_pow]
    exact hs_all.subtype (fun r => r ∉ F)
  have hs_rhs := hs_sq.mul_left ((R_F / (d_min : ℝ) ^ 2) ^ (m - 1))
  calc
    ∑' r : {r : ℕ × ℕ // r ∉ F},
        (irrepDim r.1.1 r.1.2 : ℝ) ^ 2 * su3CharRatio r.1.1 r.1.2 β ^ (2 * m)
        ≤ ∑' r : {r : ℕ × ℕ // r ∉ F}, (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) *
            (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 :=
          hs_lhs.tsum_le_tsum hterm_le hs_rhs
    _ = (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) *
          ∑' r : {r : ℕ × ℕ // r ∉ F}, (su3CharCoeff r.1.1 r.1.2 β / su3PlaqZ β) ^ 2 :=
          tsum_mul_left
    _ ≤ (R_F / (d_min : ℝ) ^ 2) ^ (m - 1) * R_F :=
          mul_le_mul_of_nonneg_left htail_RF (by positivity)
    _ = (d_min : ℝ) ^ 2 * (R_F / (d_min : ℝ) ^ 2) ^ m := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm1, pow_succ (R_F / (d_min : ℝ) ^ 2)]
          rw [mul_left_comm, mul_div_cancel₀ R_F hd_min2.ne', mul_comm]

theorem one_lt_su3TorusRatio {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ : 0 < β) :
    1 < su3TorusRatio A β := by
  have hs := summable_su3TorusTerm hA hβ
  have h01 : (0, 0) ≠ (1, 0) := by decide
  have hpair := hs.sum_le_tsum ({(0, 0), (1, 0)} : Finset (ℕ × ℕ))
    fun r _ => pow_nonneg (su3CharRatio_pos hβ).le A
  rw [Finset.sum_pair h01] at hpair
  simp only [su3CharRatio_zero_zero, one_pow] at hpair
  have hpos : 0 < su3CharRatio 1 0 β ^ A := pow_pos (su3CharRatio_pos hβ) A
  unfold su3TorusRatio
  linarith

theorem su3TorusRatio_le_su3SphereRatio {A : ℕ} (hA : 2 ≤ A) {β : ℝ} (hβ : 0 < β) :
    su3TorusRatio A β ≤ su3SphereRatio A β := by
  unfold su3TorusRatio su3SphereRatio
  refine (summable_su3TorusTerm hA hβ).tsum_le_tsum (fun r => ?_)
    (summable_su3SphereTerm hA hβ)
  have hd : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
  have hd2 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by nlinarith
  simpa using mul_le_mul_of_nonneg_right hd2 (pow_nonneg (su3CharRatio_pos hβ).le A)

/-! ### Cylinder Transfer Eigenvalues, Mass Gap, and `ℤ₃` Polyakov Vanishing -/

/-- Periodic cylinder transfer eigenvalue `λ_{p,q}(L, β) = u_{p,q}(β)^L`. -/
noncomputable def su3CylinderEig (L p q : ℕ) (β : ℝ) : ℝ :=
  su3CharRatio p q β ^ L

/-- Fundamental spatial-slice mass gap `m₁(L, β) = L · σ_{1,0}(β)`. -/
noncomputable def su3MassGap (L : ℕ) (β : ℝ) : ℝ :=
  (L : ℝ) * su3StringTension 1 0 β

theorem su3CylinderEig_bounds {L p q : ℕ} (hL : 1 ≤ L) (hpq : p ≠ 0 ∨ q ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    0 < su3CylinderEig L p q β ∧ su3CylinderEig L p q β < 1 := by
  unfold su3CylinderEig
  have hu0 : 0 < su3CharRatio p q β := su3CharRatio_pos hβ
  have hu1 : su3CharRatio p q β < 1 := su3CharRatio_lt_one hpq β
  exact ⟨pow_pos hu0 L, pow_lt_one₀ hu0.le hu1 (by omega)⟩

theorem su3MassGap_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β) :
    0 < su3MassGap L β := by
  unfold su3MassGap
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  exact mul_pos hLR (su3StringTension_pos (Or.inl one_ne_zero) hβ)

theorem su3CylinderEig_eq_exp_massGap (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    su3CylinderEig L 1 0 β = Real.exp (-su3MassGap L β) := by
  unfold su3CylinderEig su3MassGap su3StringTension
  have hu : 0 < su3CharRatio 1 0 β := su3CharRatio_pos hβ
  rw [mul_neg, neg_neg, ← Real.log_rpow hu, Real.exp_log (Real.rpow_pos_of_pos hu _),
    Real.rpow_natCast]

/-- `ℤ₃` center-orbit sum vanishes for non-zero triality `(p + 2q) % 3 ≠ 0`. -/
theorem su3Char_z3_orbit_sum_zero {p q : ℕ} (htri : irrepTriality p q ≠ 0) (θ₁ θ₂ : ℝ) :
    su3Char p q θ₁ θ₂ +
      su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) +
      su3Char p q (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3) = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi / 3 * Complex.I)
  have hrot1 : su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) =
      ω ^ (p + 2 * q) * su3Char p q θ₁ θ₂ := by
    rw [su3Char_z3_rot]
    congr 1
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hrot2 : su3Char p q (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3) =
      ω ^ (2 * (p + 2 * q)) * su3Char p q θ₁ θ₂ := by
    have ha : θ₁ + 4 * Real.pi / 3 = (θ₁ + 2 * Real.pi / 3) + 2 * Real.pi / 3 := by ring
    have hb : θ₂ + 4 * Real.pi / 3 = (θ₂ + 2 * Real.pi / 3) + 2 * Real.pi / 3 := by ring
    rw [ha, hb, su3Char_z3_rot, su3Char_z3_rot, ← mul_assoc, ← Complex.exp_add]
    congr 1
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hrot1, hrot2]
  have hfac : su3Char p q θ₁ θ₂ + ω ^ (p + 2 * q) * su3Char p q θ₁ θ₂ +
      ω ^ (2 * (p + 2 * q)) * su3Char p q θ₁ θ₂ =
      (1 + ω ^ (p + 2 * q) + (ω ^ (p + 2 * q)) ^ 2) * su3Char p q θ₁ θ₂ := by
    rw [pow_mul', two_mul]
    ring
  rw [hfac]
  let ζ : ℂ := ω ^ (p + 2 * q)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hexp : (3 : ℕ) * (2 * (Real.pi : ℂ) / 3 * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_two_pi_mul_I]
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp [ζ]
    rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hζ_ne : ζ ≠ 1 := by
    unfold irrepTriality at htri
    let r : ℕ := (p + 2 * q) % 3
    have hr : r = 1 ∨ r = 2 := by omega
    have hmod : ω ^ (p + 2 * q) = ω ^ r := by
      have hdiv : p + 2 * q = 3 * ((p + 2 * q) / 3) + r := (Nat.div_add_mod _ _).symm
      rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul]
    have hω_im : ω.im = Real.sin (2 * Real.pi / 3) := by
      dsimp [ω]
      rw [show (2 * (Real.pi : ℂ) / 3 * Complex.I) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
    have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rcases hr with hr1 | hr2
    · change ω ^ (p + 2 * q) ≠ 1
      rw [hmod, hr1, pow_one]
      intro h1
      have him := congrArg Complex.im h1
      rw [hω_im, Complex.one_im] at him
      linarith
    · change ω ^ (p + 2 * q) ≠ 1
      rw [hmod, hr2]
      have hω2 : ω ^ 2 = star ω := by
        have hmul : ω * ω ^ 2 = 1 := by rw [← pow_succ', hω3]
        have hconj : ω * star ω = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          have hnorm : ‖ω‖ = 1 := by
            dsimp [ω]
            rw [show (2 * (Real.pi : ℂ) / 3 * Complex.I) =
              ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          simp [hnorm]
        exact (mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans hconj.symm))
      rw [hω2]
      intro h1
      have him := congrArg Complex.im h1
      rw [Complex.star_def, Complex.conj_im, hω_im, Complex.one_im] at him
      linarith
  have hcycl : 1 + ζ + ζ ^ 2 = 0 := by
    have hdiff : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
      calc (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
      _ = 0 := by rw [hζ3, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hζ_ne)
  change (1 + ζ + ζ ^ 2) * su3Char p q θ₁ θ₂ = 0
  rw [hcycl, zero_mul]

/-! ### Exact `T²` Fundamental 2-Point Correlator, Creutz Ratio, and Thermodynamic Limit -/

/-- Exact `T²` normalized fundamental Polyakov 2-point correlator `(1/3)⟨Tr P₀ Tr P_R^*⟩_{L×T}`. -/
noncomputable def su3TorusFundCorr (L R T : ℕ) (β : ℝ) : ℝ :=
  (∑' r : ℕ × ℕ, su3CharRatio r.1 r.2 β ^ (L * R) *
    (su3CharRatio (r.1 + 1) r.2 β ^ (L * (T - R)) +
      (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (T - R)) else 0) +
      (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (T - R)) else 0))) /
    su3TorusRatio (L * T) β

private theorem tsum_tendsto_of_dominated {ι : Type*} {F : ℕ → ι → ℝ} {g b : ι → ℝ}
    (hb : Summable b)
    (hlim : ∀ i : ι, Filter.Tendsto (fun n : ℕ => F n i) Filter.atTop (nhds (g i)))
    (hbd : ∀ n : ℕ, ∀ i : ι, ‖F n i‖ ≤ b i) :
    Filter.Tendsto (fun n : ℕ => ∑' i : ι, F n i) Filter.atTop (nhds (∑' i : ι, g i)) := by
  classical
  have hg_bd : ∀ i : ι, ‖g i‖ ≤ b i := fun i =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim i))
      (Filter.Eventually.of_forall fun n => hbd n i)
  have hg_sum : Summable g := Summable.of_norm_bounded hb hg_bd
  have hF_sum : ∀ n : ℕ, Summable (F n) := fun n => Summable.of_norm_bounded hb (hbd n)
  have hfin_lim_all : ∀ s : Finset ι,
      Filter.Tendsto (fun n : ℕ => ∑ i ∈ s, |F n i - g i|) Filter.atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [show (0 : ℝ) = 0 + 0 by ring]
        refine Filter.Tendsto.add ?_ ih
        have hsub := (hlim a).sub_const (g a)
        rw [sub_self] at hsub
        have habs : Filter.Tendsto (fun n : ℕ => |F n a - g a|) Filter.atTop (nhds 0) := by
          have ht := continuous_abs.continuousAt.tendsto.comp hsub
          dsimp only [Function.comp_def] at ht
          simpa [abs_zero] using ht
        exact habs
  have fin_eq : ∀ (s : Finset ι) (h : ι → ℝ),
      (∑' i : ↑(s : Set ι), h i.1) = ∑ i ∈ s, h i := fun s h => by
    have h1 : (∑' i : ↑(s : Set ι), h i.1) = ∑' i : ↥s, h (i : ι) :=
      ((Equiv.subtypeEquivRight (fun _ => Finset.mem_coe)).symm.tsum_eq
        (fun y : ↥s => h (y : ι))).symm
    exact h1.trans (Finset.tsum_subtype s h)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hb.hasSum (ε / 4) (by positivity))
    with ⟨s₀, hs₀⟩
  have htail : ∑' i : ↑((s₀ : Set ι)ᶜ), b i.1 < ε / 4 := by
    have hdist := hs₀ s₀ le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    have hsp := (hb.tsum_subtype_add_tsum_subtype_compl (s₀ : Set ι)).symm
    rw [fin_eq s₀ b] at hsp
    linarith
  have hfin_lim := hfin_lim_all s₀
  rcases (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hdiff_sum : Summable (fun i : ι => F n i - g i) := (hF_sum n).sub hg_sum
  have hsub_tsum : (∑' i : ι, F n i) - ∑' i : ι, g i = ∑' i : ι, (F n i - g i) :=
    ((hF_sum n).tsum_sub hg_sum).symm
  have hsp := (hdiff_sum.tsum_subtype_add_tsum_subtype_compl (s₀ : Set ι)).symm
  rw [hsub_tsum, hsp, fin_eq s₀ (fun i => F n i - g i)]
  have hb_sub : Summable (fun i : ↑((s₀ : Set ι)ᶜ) => b i.1) := hb.subtype _
  have hd_sub : Summable (fun i : ↑((s₀ : Set ι)ᶜ) => F n i.1 - g i.1) := hdiff_sum.subtype _
  have htail_diff : |∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)| ≤
      2 * ∑' i : ↑((s₀ : Set ι)ᶜ), b i.1 := by
    calc |∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)|
        = ‖∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' i : ↑((s₀ : Set ι)ᶜ), ‖F n i.1 - g i.1‖ := norm_tsum_le_tsum_norm hd_sub.norm
      _ ≤ ∑' i : ↑((s₀ : Set ι)ᶜ), 2 * b i.1 := by
            refine hd_sub.norm.tsum_le_tsum (fun i => ?_) (hb_sub.mul_left 2)
            calc ‖F n i.1 - g i.1‖
                ≤ ‖F n i.1‖ + ‖g i.1‖ := norm_sub_le _ _
              _ ≤ b i.1 + b i.1 := add_le_add (hbd n i.1) (hg_bd i.1)
              _ = 2 * b i.1 := by ring
      _ = 2 * ∑' i : ↑((s₀ : Set ι)ᶜ), b i.1 := tsum_mul_left
  have hfin_lt : ∑ i ∈ s₀, |F n i - g i| < ε / 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hd
    exact hd
  have htri : |∑ i ∈ s₀, (F n i - g i) + ∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)| ≤
      (∑ i ∈ s₀, |F n i - g i|) + |∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  linarith

private theorem summable_if_injOn {p : ℕ × ℕ → Prop} [DecidablePred p]
    (φ : ℕ × ℕ → ℕ × ℕ) (hφ : Set.InjOn φ {r | p r}) (u : ℕ × ℕ → ℝ)
    (hu_nn : ∀ r, 0 ≤ u r) (hu : Summable u) :
    Summable (fun r : ℕ × ℕ => if p r then u (φ r) else 0) := by
  refine summable_of_sum_le (c := ∑' s : ℕ × ℕ, u s)
    (fun r => by split_ifs <;> [exact hu_nn (φ r); exact le_rfl]) fun G => ?_
  have hfilt : (∑ r ∈ G, if p r then u (φ r) else 0) =
      ∑ r ∈ G.filter p, u (φ r) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hinj : Set.InjOn φ (G.filter p) := fun a ha b hb =>
    hφ (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
       (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
  rw [← Finset.sum_image (f := u) hinj]
  exact hu.sum_le_tsum _ fun r _ => hu_nn r

private theorem summable_shift_fst (u : ℕ × ℕ → ℝ) (hu : Summable u) :
    Summable (fun r : ℕ × ℕ => u (r.1 + 1, r.2)) :=
  hu.comp_injective fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2

private theorem summable_shift_if_fst (u : ℕ × ℕ → ℝ) (hu_nn : ∀ r, 0 ≤ u r) (hu : Summable u) :
    Summable (fun r : ℕ × ℕ => if 0 < r.1 then u (r.1 - 1, r.2 + 1) else 0) :=
  summable_if_injOn (fun r => (r.1 - 1, r.2 + 1)) (by
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
    rw [Set.mem_ofPred_eq] at ha hb
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (by omega) (by omega)) u hu_nn hu

private theorem summable_shift_if_snd (u : ℕ × ℕ → ℝ) (hu_nn : ∀ r, 0 ≤ u r) (hu : Summable u) :
    Summable (fun r : ℕ × ℕ => if 0 < r.2 then u (r.1, r.2 - 1) else 0) :=
  summable_if_injOn (fun r => (r.1, r.2 - 1)) (by
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hab
    rw [Set.mem_ofPred_eq] at ha hb
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (by omega)) u hu_nn hu

theorem tendsto_su3TorusRatio_thermodynamic {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun A : ℕ => su3TorusRatio A β) Filter.atTop (nhds 1) := by
  have hlim : ∀ r : ℕ × ℕ,
      Filter.Tendsto (fun A : ℕ => su3CharRatio r.1 r.2 β ^ A) Filter.atTop
        (nhds (if r = (0, 0) then 1 else 0)) := by
    intro r
    by_cases hr : r = (0, 0)
    · subst hr
      simp
    · simp only [hr, ↓reduceIte]
      have hne : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hr (Prod.ext hc.1 hc.2)
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (su3CharRatio_pos hβ).le
        (su3CharRatio_lt_one hne β)
  let b : ℕ × ℕ → ℝ := fun r => su3CharRatio r.1 r.2 β ^ 2
  have hb_sum : Summable b := summable_su3TorusTerm le_rfl hβ
  have hbd : ∀ n : ℕ, ∀ r : ℕ × ℕ,
      ‖su3CharRatio r.1 r.2 β ^ (n + 2)‖ ≤ b r := by
    intro n r
    have hu0 : 0 ≤ su3CharRatio r.1 r.2 β := (su3CharRatio_pos hβ).le
    have hu1 : su3CharRatio r.1 r.2 β ≤ 1 := su3CharRatio_le_one r.1 r.2 β
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _)]
    dsimp [b]
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu0 hu1)
  have hshift := tsum_tendsto_of_dominated hb_sum
    (fun r => (hlim r).comp (Filter.tendsto_add_atTop_nat 2)) hbd
  have htsum_eq : (∑' r : ℕ × ℕ, (if r = (0, 0) then (1 : ℝ) else 0)) = 1 := by
    rw [tsum_eq_single (0, 0)]
    · simp
    · intro r hr; simp [hr]
  rw [htsum_eq] at hshift
  unfold su3TorusRatio
  exact (Filter.tendsto_add_atTop_iff_nat 2).mp hshift

theorem tendsto_su3TorusFundCorr_cylinder {L R : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun T : ℕ => su3TorusFundCorr L R T β) Filter.atTop
      (nhds (su3CharRatio 1 0 β ^ (L * R))) := by
  let N0 := R + 2
  let term : ℕ → ℕ × ℕ → ℝ := fun n r =>
    su3CharRatio r.1 r.2 β ^ (L * R) *
      (su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R)) +
        (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R)) else 0) +
        (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R)) else 0))
  let limTerm : ℕ × ℕ → ℝ := fun r =>
    if r = (0, 1) then su3CharRatio 0 1 β ^ (L * R) else 0
  let bound : ℕ × ℕ → ℝ := fun r =>
    su3CharRatio (r.1 + 1) r.2 β ^ 2 +
      (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ 2 else 0) +
      (if r = (0, 1) then su3CharRatio 0 1 β ^ (L * R)
       else if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ 2 else 0)
  have hlim_r : ∀ r : ℕ × ℕ, Filter.Tendsto (fun n : ℕ => term n r) Filter.atTop
      (nhds (limTerm r)) := by
    intro r
    have hexp_top : Filter.Tendsto (fun n : ℕ => L * (n + N0 - R)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M, fun n hn => ?_⟩
      have hsub : n + N0 - R = n + 2 := by dsimp [N0]; omega
      rw [hsub]
      exact le_trans hn (by nlinarith)
    have hp1 : Filter.Tendsto
        (fun n : ℕ => su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R))) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (su3CharRatio_pos hβ).le
        (su3CharRatio_lt_one (Or.inl (Nat.succ_ne_zero _)) β)).comp hexp_top
    have hp2 : Filter.Tendsto
        (fun n : ℕ =>
          if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R)) else 0)
        Filter.atTop (nhds 0) := by
      by_cases h1 : 0 < r.1
      · simp only [h1, ↓reduceIte]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (su3CharRatio_pos hβ).le
          (su3CharRatio_lt_one (Or.inr (Nat.succ_ne_zero _)) β)).comp hexp_top
      · simp [h1]
    have hp3 : Filter.Tendsto
        (fun n : ℕ => if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R)) else 0)
        Filter.atTop (nhds (if r = (0, 1) then 1 else 0)) := by
      by_cases hr01 : r = (0, 1)
      · subst hr01
        simp
      · simp only [hr01, ↓reduceIte]
        by_cases h2 : 0 < r.2
        · simp only [h2, ↓reduceIte]
          have hne : r.1 ≠ 0 ∨ r.2 - 1 ≠ 0 := by
            by_contra hc
            push Not at hc
            exact hr01 (Prod.ext hc.1 (by omega))
          exact (tendsto_pow_atTop_nhds_zero_of_lt_one (su3CharRatio_pos hβ).le
            (su3CharRatio_lt_one hne β)).comp hexp_top
        · simp [h2]
    have hsum := (hp1.add hp2).add hp3
    have hmul := (tendsto_const_nhds (x := su3CharRatio r.1 r.2 β ^ (L * R))).mul hsum
    have hlim_eq : su3CharRatio r.1 r.2 β ^ (L * R) *
        ((0 + 0) + if r = (0, 1) then (1 : ℝ) else 0) = limTerm r := by
      dsimp [limTerm]
      by_cases hr01 : r = (0, 1)
      · simp [hr01]
      · simp [hr01]
    rw [hlim_eq] at hmul
    exact hmul
  have hs_all := summable_su3TorusTerm le_rfl hβ
  have hs_bound : Summable bound := by
    have hs1 : Summable (fun r : ℕ × ℕ => su3CharRatio (r.1 + 1) r.2 β ^ 2) :=
      summable_shift_fst (fun s => su3CharRatio s.1 s.2 β ^ 2) hs_all
    have hs2 : Summable (fun r : ℕ × ℕ =>
        if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ 2 else 0) :=
      summable_shift_if_fst (fun s => su3CharRatio s.1 s.2 β ^ 2) (fun _ => sq_nonneg _) hs_all
    have hs3a : Summable (fun r : ℕ × ℕ =>
        if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ 2 else 0) :=
      summable_shift_if_snd (fun s => su3CharRatio s.1 s.2 β ^ 2) (fun _ => sq_nonneg _) hs_all
    have hs3b : Summable (fun r : ℕ × ℕ =>
        if r = (0, 1) then su3CharRatio 0 1 β ^ (L * R) else 0) := by
      refine summable_of_ne_finset_zero (s := {(0, 1)}) fun r hr => ?_
      simp [Finset.mem_singleton.not.mp hr]
    have hs3 : Summable (fun r : ℕ × ℕ =>
        if r = (0, 1) then su3CharRatio 0 1 β ^ (L * R)
        else if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ 2 else 0) := by
      refine Summable.of_nonneg_of_le (fun r => by
          split_ifs
          · exact pow_nonneg (su3CharRatio_pos hβ).le _
          · exact sq_nonneg _
          · exact le_rfl)
        (fun r => ?_) (hs3b.add hs3a)
      by_cases h : r = (0, 1)
      · simp only [h, ↓reduceIte]
        exact le_add_of_nonneg_right (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      · simp only [h, ↓reduceIte]
        exact le_add_of_nonneg_left le_rfl
    exact (hs1.add hs2).add hs3
  have hbd : ∀ n : ℕ, ∀ r : ℕ × ℕ, ‖term n r‖ ≤ bound r := by
    intro n r
    have hu_nn : ∀ a b, 0 ≤ su3CharRatio a b β := fun _ _ => (su3CharRatio_pos hβ).le
    have hu_le : ∀ a b, su3CharRatio a b β ≤ 1 := fun a b => su3CharRatio_le_one a b β
    have hpow2 : ∀ a b, su3CharRatio a b β ^ (L * (n + N0 - R)) ≤ su3CharRatio a b β ^ 2 := by
      intro a b
      have hsub : n + N0 - R = n + 2 := by dsimp [N0]; omega
      have hge2 : 2 ≤ L * (n + N0 - R) := by rw [hsub]; nlinarith
      have hsp : L * (n + N0 - R) = 2 + (L * (n + N0 - R) - 2) := by omega
      rw [hsp, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hu_nn _ _) (hu_le _ _))
    have hlr_le1 : su3CharRatio r.1 r.2 β ^ (L * R) ≤ 1 := pow_le_one₀ (hu_nn _ _) (hu_le _ _)
    have hterm_nn : 0 ≤ term n r := by
      dsimp [term]
      refine mul_nonneg (pow_nonneg (hu_nn _ _) _) (add_nonneg (add_nonneg
        (pow_nonneg (hu_nn _ _) _)
        (by split_ifs <;> [exact pow_nonneg (hu_nn _ _) _; exact le_rfl]))
        (by split_ifs <;> [exact pow_nonneg (hu_nn _ _) _; exact le_rfl]))
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn]
    dsimp [term, bound]
    have ht1 :
        su3CharRatio r.1 r.2 β ^ (L * R) *
            su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R)) ≤
          su3CharRatio (r.1 + 1) r.2 β ^ 2 := by
      calc su3CharRatio r.1 r.2 β ^ (L * R) * su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R))
          ≤ 1 * su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R)) :=
            mul_le_mul_of_nonneg_right hlr_le1 (pow_nonneg (hu_nn _ _) _)
        _ = su3CharRatio (r.1 + 1) r.2 β ^ (L * (n + N0 - R)) := one_mul _
        _ ≤ su3CharRatio (r.1 + 1) r.2 β ^ 2 := hpow2 _ _
    have ht2 : su3CharRatio r.1 r.2 β ^ (L * R) *
        (if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R)) else 0) ≤
        if 0 < r.1 then su3CharRatio (r.1 - 1) (r.2 + 1) β ^ 2 else 0 := by
      by_cases h1 : 0 < r.1
      · simp only [h1, ↓reduceIte]
        calc
          su3CharRatio r.1 r.2 β ^ (L * R) *
              su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R))
              ≤ 1 * su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R)) :=
                mul_le_mul_of_nonneg_right hlr_le1 (pow_nonneg (hu_nn _ _) _)
          _ = su3CharRatio (r.1 - 1) (r.2 + 1) β ^ (L * (n + N0 - R)) := one_mul _
          _ ≤ su3CharRatio (r.1 - 1) (r.2 + 1) β ^ 2 := hpow2 _ _
      · simp [h1]
    have ht3 : su3CharRatio r.1 r.2 β ^ (L * R) *
        (if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R)) else 0) ≤
        if r = (0, 1) then su3CharRatio 0 1 β ^ (L * R)
        else if 0 < r.2 then su3CharRatio r.1 (r.2 - 1) β ^ 2 else 0 := by
      by_cases hr01 : r = (0, 1)
      · subst hr01; simp
      · simp only [hr01, ↓reduceIte]
        by_cases h2 : 0 < r.2
        · simp only [h2, ↓reduceIte]
          calc su3CharRatio r.1 r.2 β ^ (L * R) * su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R))
              ≤ 1 * su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R)) :=
                mul_le_mul_of_nonneg_right hlr_le1 (pow_nonneg (hu_nn _ _) _)
            _ = su3CharRatio r.1 (r.2 - 1) β ^ (L * (n + N0 - R)) := one_mul _
            _ ≤ su3CharRatio r.1 (r.2 - 1) β ^ 2 := hpow2 _ _
        · simp [h2]
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add ht1 ht2) ht3
  have hnum_shift := tsum_tendsto_of_dominated hs_bound hlim_r hbd
  have htsum_lim : (∑' r : ℕ × ℕ, limTerm r) = su3CharRatio 1 0 β ^ (L * R) := by
    rw [tsum_eq_single (0, 1)]
    · simp [limTerm, su3CharRatio_conj 0 1 β]
    · intro r hr; simp [limTerm, hr]
  rw [htsum_lim] at hnum_shift
  have hden_lim :
      Filter.Tendsto (fun n : ℕ => su3TorusRatio (L * (n + N0)) β) Filter.atTop (nhds 1) := by
    have hmul_top : Filter.Tendsto (fun n : ℕ => L * (n + N0)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M, fun n hn => le_trans hn (by nlinarith)⟩
    exact (tendsto_su3TorusRatio_thermodynamic hβ).comp hmul_top
  have hdiv := hnum_shift.div hden_lim one_ne_zero
  rw [div_one] at hdiv
  rw [← Filter.tendsto_add_atTop_iff_nat N0]
  exact hdiv

/-- Exact Creutz ratio cancellation extracting `σ_{p,q}(β)` from planar Wilson loop ratios. -/
theorem su3CreutzRatio_eq_stringTension (p q R T : ℕ) {β : ℝ} (hβ : 0 < β) :
    let W : ℕ → ℕ → ℝ := fun r t => su3CharRatio p q β ^ (r * t);
    -Real.log ((W (R + 1) (T + 1) * W R T) / (W (R + 1) T * W R (T + 1))) =
      su3StringTension p q β := by
  intro W
  have hu : su3CharRatio p q β ≠ 0 := (su3CharRatio_pos hβ).ne'
  have hW : (W (R + 1) (T + 1) * W R T) / (W (R + 1) T * W R (T + 1)) = su3CharRatio p q β := by
    dsimp [W]
    rw [← pow_add, ← pow_add]
    have h1 : (R + 1) * (T + 1) + R * T = (R + 1) * T + R * (T + 1) + 1 := by ring
    rw [h1, pow_succ]
    have hden : su3CharRatio p q β ^ ((R + 1) * T + R * (T + 1)) ≠ 0 := pow_ne_zero _ hu
    field_simp [hden]
  rw [hW]
  rfl

/-! ### Bundled Paper Theorem (`thm:su3-migdal-torus`) -/

/-- Bundled `thm:su3-migdal-torus` theorem. -/
theorem thm_su3_migdal_torus {A L R p q : ℕ} (hA : 2 ≤ A) (hL : 1 ≤ L)
    (hpq : p ≠ 0 ∨ q ≠ 0) (htri : irrepTriality p q ≠ 0) {β : ℝ} (hβ : 0 < β)
    (F : Finset (ℕ × ℕ)) (θ₁ θ₂ : ℝ) :
    ∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 ≤ su3PlaqZ (2 * β) ∧
      1 < su3TorusRatio A β ∧
      su3TorusRatio A β ≤ su3SphereRatio A β ∧
      0 < su3CylinderEig L p q β ∧
      su3CylinderEig L p q β < 1 ∧
      0 < su3MassGap L β ∧
      su3Char p q θ₁ θ₂ +
        su3Char p q (θ₁ + 2 * Real.pi / 3) (θ₂ + 2 * Real.pi / 3) +
        su3Char p q (θ₁ + 4 * Real.pi / 3) (θ₂ + 4 * Real.pi / 3) = 0 ∧
      Filter.Tendsto (fun T' : ℕ => su3TorusFundCorr L R T' β) Filter.atTop
        (nhds (su3CharRatio 1 0 β ^ (L * R))) ∧
      Filter.Tendsto (fun A' : ℕ => su3TorusRatio A' β) Filter.atTop (nhds 1) :=
  ⟨su3_bessel_inequality F β, one_lt_su3TorusRatio hA hβ,
    su3TorusRatio_le_su3SphereRatio hA hβ,
    (su3CylinderEig_bounds hL hpq hβ).1, (su3CylinderEig_bounds hL hpq hβ).2,
    su3MassGap_pos hL hβ, su3Char_z3_orbit_sum_zero htri θ₁ θ₂,
    tendsto_su3TorusFundCorr_cylinder hL hβ, tendsto_su3TorusRatio_thermodynamic hβ⟩

end

end BotgeAnalysisLean
