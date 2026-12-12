/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3BesselPositivity

/-!
# Strong-Coupling Limit and Strict Monotonicity for 2D `SU(3)` Lattice Gauge Theory

Proves explicit rational strong-coupling bounds for `su3PlaqZ β`, `su3CharCoeff 1 0 β`, and
`su3CharRatio 1 0 β` on `0 < β ≤ 1 / 2`, deduces `u_{1,0}(β) / β → 1 / 18` as `β → 0⁺`,
differentiates `u_{1,0}(β)` via exact variance representation, and proves
`StrictMono (su3CharRatio 1 0)` and `StrictAntiOn (su3StringTension 1 0) (Set.Ioi 0)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Reusable Positivity Lemma on a Compact 2D Box -/

theorem box_double_integral_pos {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {h : ℝ → ℝ → ℝ} (hh_cont : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hh_nn : ∀ x y : ℝ, 0 ≤ h x y)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (hy₀ : y₀ ∈ Set.Ioo c d) (hpos : 0 < h x₀ y₀) :
    0 < ∫ x in a..b, ∫ y in c..d, h x y := by
  have hcont_y : ∀ x : ℝ, Continuous (fun y : ℝ => h x y) := fun x =>
    hh_cont.comp (continuous_const.prodMk continuous_id)
  have hcont_outer : Continuous (fun x : ℝ => ∫ y in c..d, h x y) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := h) ?_ c d
    exact hh_cont
  have hI_nn : ∀ x : ℝ, 0 ≤ ∫ y in c..d, h x y := fun x =>
    intervalIntegral.integral_nonneg hcd.le (fun y _ => hh_nn x y)
  have hinner_pos : 0 < ∫ y in c..d, h x₀ y := by
    have hm : ContinuousOn (fun y : ℝ => h x₀ y) (Set.Icc c d) :=
      (hcont_y x₀).continuousOn
    exact intervalIntegral.integral_pos hcd hm
      (fun y _ => hh_nn x₀ y) ⟨y₀, Set.Ioo_subset_Icc_self hy₀, hpos⟩
  exact intervalIntegral.integral_pos hab hcont_outer.continuousOn
    (fun x _ => hI_nn x) ⟨x₀, Set.Ioo_subset_Icc_self hx₀, hinner_pos⟩

/-! ### Real Weyl Integral Helpers -/

private theorem su3WeylIntegral_one_real :
    (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ = 1 := by
  have h1 := congrArg Complex.re su3Weyl_one
  have hof : ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) =
      ((∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ : ℝ) : ℂ) := by
    have hinner : ∀ θ₁ : ℝ, ∫ θ₂ in (-Real.pi)..Real.pi, (su3VandermondeSq θ₁ θ₂ : ℂ) =
        ((∫ θ₂ in (-Real.pi)..Real.pi, su3VandermondeSq θ₁ θ₂ : ℝ) : ℂ) :=
      fun _ => intervalIntegral.integral_ofReal
    simp_rw [hinner]
    exact intervalIntegral.integral_ofReal
  have heq : su3WeylIntegral (fun _ _ => (1 : ℂ)) =
      (((6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ : ℝ) : ℂ) := by
    unfold su3WeylIntegral
    simp only [mul_one]
    rw [hof]
    push_cast
    rfl
  rw [heq, Complex.ofReal_re] at h1
  exact h1

private theorem su3WeylIntegral_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) :
    su3WeylIntegral (fun θ₁ θ₂ => c * f θ₁ θ₂) = c * su3WeylIntegral f := by
  unfold su3WeylIntegral
  have hpull : (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) * (c * f θ₁ θ₂)) =
      c * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        (su3VandermondeSq θ₁ θ₂ : ℂ) * f θ₁ θ₂ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ => ?_
    ring
  rw [hpull]
  ring

private theorem su3WeylIntegral_add {f g : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    su3WeylIntegral (fun θ₁ θ₂ => f θ₁ θ₂ + g θ₁ θ₂) =
      su3WeylIntegral f + su3WeylIntegral g := by
  unfold su3WeylIntegral
  rw [← mul_add]
  congr 1
  have hvf : Continuous (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ) * f p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul hf
  have hvg : Continuous (fun p : ℝ × ℝ => (su3VandermondeSq p.1 p.2 : ℂ) * g p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul hg
  have hcf : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) * f θ₁ θ₂) := continuous_intervalIntegral_pi hvf
  have hcg : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
      (su3VandermondeSq θ₁ θ₂ : ℂ) * g θ₁ θ₂) := continuous_intervalIntegral_pi hvg
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun θ₂ _ => ?_
      ring
    · exact (hvf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hvg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact hcf.intervalIntegrable _ _
  · exact hcg.intervalIntegrable _ _

private theorem norm_box_integral_le {V : ℝ → ℝ → ℝ} (c B : ℝ) (hc : 0 ≤ c)
    (hV_cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2))
    (hV_nn : ∀ θ₁ θ₂ : ℝ, 0 ≤ V θ₁ θ₂)
    (hV_one : c * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, V θ₁ θ₂ = 1)
    {f : ℝ → ℝ → ℂ} (hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hB : ∀ θ₁ θ₂ : ℝ, ‖f θ₁ θ₂‖ ≤ B) :
    c * ‖∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖ ≤ B := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf_prod_cont : Continuous (fun p : ℝ × ℝ => (V p.1 p.2 : ℂ) * f p.1 p.2) :=
    (Complex.continuous_ofReal.comp hV_cont).mul hf_cont
  have hf_y_cont : ∀ θ₁ : ℝ,
      Continuous (fun θ₂ : ℝ => (V θ₁ θ₂ : ℂ) * f θ₁ θ₂) := fun θ₁ =>
    hf_prod_cont.comp (continuous_const.prodMk continuous_id)
  have hinner_le : ∀ θ₁ : ℝ,
      ‖∫ θ₂ in (-Real.pi)..Real.pi, (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖ ≤
        ∫ θ₂ in (-Real.pi)..Real.pi, B * V θ₁ θ₂ := fun θ₁ => by
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖
          ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi,
              ‖(V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, B * V θ₁ θ₂ := by
          refine setIntegral_mono_on (hf_y_cont θ₁).integrableOn_Ioc.norm
            ((continuous_const.mul
              (hV_cont.comp (continuous_const.prodMk continuous_id))).integrableOn_Ioc)
            measurableSet_Ioc fun θ₂ _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hV_nn θ₁ θ₂), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB θ₁ θ₂) (hV_nn θ₁ θ₂)
  have houter_cont_re : Continuous (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
      B * V θ₁ θ₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.mul hV_cont) (-Real.pi) Real.pi
  have houter_cont_c : Continuous (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
      (V θ₁ θ₂ : ℂ) * f θ₁ θ₂) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf_prod_cont (-Real.pi) Real.pi
  have houter_le :
      ‖∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖ ≤
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          B * V θ₁ θ₂ := by
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₁ in Set.Ioc (-Real.pi) Real.pi,
          ∫ θ₂ in (-Real.pi)..Real.pi, (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖
          ≤ ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi,
              ‖∫ θ₂ in (-Real.pi)..Real.pi, (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi,
            ∫ θ₂ in (-Real.pi)..Real.pi, B * V θ₁ θ₂ :=
          setIntegral_mono_on houter_cont_c.integrableOn_Ioc.norm
            houter_cont_re.integrableOn_Ioc measurableSet_Ioc fun θ₁ _ => hinner_le θ₁
  have hB_one : c * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      B * V θ₁ θ₂ = B := by
    have hpull : (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        B * V θ₁ θ₂) =
        B * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, V θ₁ θ₂ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
    rw [hpull, mul_left_comm, hV_one, mul_one]
  calc
    c * ‖∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        (V θ₁ θ₂ : ℂ) * f θ₁ θ₂‖
        ≤ c * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            B * V θ₁ θ₂ := mul_le_mul_of_nonneg_left houter_le hc
    _ = B := hB_one

theorem norm_su3WeylIntegral_le {f : ℝ → ℝ → ℂ} {B : ℝ}
    (hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hB : ∀ θ₁ θ₂ : ℝ, ‖f θ₁ θ₂‖ ≤ B) :
    ‖su3WeylIntegral f‖ ≤ B := by
  unfold su3WeylIntegral
  have hc_pos : 0 < (6 * (2 * Real.pi) ^ 2)⁻¹ := by positivity
  have hnorm_c : ‖((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹‖ = (6 * (2 * Real.pi) ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hnorm_c]
  exact norm_box_integral_le ((6 * (2 * Real.pi) ^ 2)⁻¹) B hc_pos.le
    continuous_su3VandermondeSq su3VandermondeSq_nonneg su3WeylIntegral_one_real hf_cont hB

/-! ### Strong-Coupling Expansion and Limit `u_{1,0}(β) / β → 1 / 18` (`β → 0⁺`) -/

private theorem su3WeylIntegral_cosTrace :
    su3WeylIntegral (fun θ₁ θ₂ => (su3CosTrace θ₁ θ₂ : ℂ)) = 0 := by
  have heq : (fun θ₁ θ₂ : ℝ => (su3CosTrace θ₁ θ₂ : ℂ)) =
      fun θ₁ θ₂ : ℝ => (1 / 2 : ℂ) * (star (su3Char 0 0 θ₁ θ₂) * su3Char 1 0 θ₁ θ₂ +
        star (su3Char 0 0 θ₁ θ₂) * su3Char 0 1 θ₁ θ₂) := by
    ext θ₁ θ₂
    rw [su3CosTrace_eq_sum_chars θ₁ θ₂, su3Char_zero_zero]
    simp
  rw [heq, su3WeylIntegral_const_mul]
  have hf1 : Continuous (fun p : ℝ × ℝ => star (su3Char 0 0 p.1 p.2) * su3Char 1 0 p.1 p.2) :=
    (continuous_su3Char 0 0).star.mul (continuous_su3Char 1 0)
  have hf2 : Continuous (fun p : ℝ × ℝ => star (su3Char 0 0 p.1 p.2) * su3Char 0 1 p.1 p.2) :=
    (continuous_su3Char 0 0).star.mul (continuous_su3Char 0 1)
  rw [su3WeylIntegral_add hf1 hf2, su3Weyl_orthonormal 0 0 1 0, su3Weyl_orthonormal 0 0 0 1]
  simp

private theorem su3WeylIntegral_cosTrace_mul_fund :
    su3WeylIntegral (fun θ₁ θ₂ => (su3CosTrace θ₁ θ₂ : ℂ) * star (su3Char 1 0 θ₁ θ₂)) =
      1 / 2 := by
  have heq : (fun θ₁ θ₂ : ℝ => (su3CosTrace θ₁ θ₂ : ℂ) * star (su3Char 1 0 θ₁ θ₂)) =
      fun θ₁ θ₂ : ℝ => (1 / 2 : ℂ) * (star (su3Char 1 0 θ₁ θ₂) * su3Char 1 0 θ₁ θ₂ +
        star (su3Char 1 0 θ₁ θ₂) * su3Char 0 1 θ₁ θ₂) := by
    ext θ₁ θ₂
    rw [su3CosTrace_eq_sum_chars θ₁ θ₂]
    ring
  rw [heq, su3WeylIntegral_const_mul]
  have hf1 : Continuous (fun p : ℝ × ℝ => star (su3Char 1 0 p.1 p.2) * su3Char 1 0 p.1 p.2) :=
    (continuous_su3Char 1 0).star.mul (continuous_su3Char 1 0)
  have hf2 : Continuous (fun p : ℝ × ℝ => star (su3Char 1 0 p.1 p.2) * su3Char 0 1 p.1 p.2) :=
    (continuous_su3Char 1 0).star.mul (continuous_su3Char 0 1)
  rw [su3WeylIntegral_add hf1 hf2, su3Weyl_orthonormal 1 0 1 0, su3Weyl_orthonormal 1 0 0 1]
  simp

private theorem exp_linear_err_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x)| ≤ x ^ 2 := by
  have hb := Real.exp_bound (n := 2) hx (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hnum : ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * ((2 : ℕ) : ℝ))) = 3 / 4 := by
    norm_num
  rw [hnum, sq_abs] at hb
  nlinarith [sq_nonneg x]

theorem su3PlaqZ_strong_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |su3PlaqZ β - 1| ≤ β ^ 2 := by
  have hz : (su3PlaqZ β : ℂ) = su3WeylIntegral
      (fun θ₁ θ₂ => ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ)) := by
    unfold su3PlaqZ
    have h := (su3Weyl_boltzmann_eq_barsCreutz 0 0 β).symm
    have hchi : (fun θ₁ θ₂ : ℝ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 0 0 θ₁ θ₂)) =
        fun θ₁ θ₂ : ℝ => ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) := by
      ext θ₁ θ₂
      rw [su3Char_zero_zero, star_one, mul_one, ← Complex.ofReal_exp]
    rwa [hchi] at h
  have hlin : (1 : ℂ) = su3WeylIntegral
      (fun θ₁ θ₂ => ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) := by
    have heq : (fun θ₁ θ₂ : ℝ => ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) =
        fun θ₁ θ₂ : ℝ => (1 : ℂ) + ((β / 3 : ℂ) * (su3CosTrace θ₁ θ₂ : ℂ)) := by
      ext θ₁ θ₂; push_cast; ring
    rw [heq, su3WeylIntegral_add continuous_const
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_su3CosTrace)),
      su3WeylIntegral_const_mul, su3Weyl_one, su3WeylIntegral_cosTrace]
    ring
  have hsub : ((su3PlaqZ β - 1 : ℝ) : ℂ) = su3WeylIntegral (fun θ₁ θ₂ =>
      ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) - (1 + (β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hz, hlin]
    have hsub_eq : su3WeylIntegral
          (fun θ₁ θ₂ => ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ)) -
        su3WeylIntegral (fun θ₁ θ₂ => ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) =
        su3WeylIntegral (fun θ₁ θ₂ => ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ)) +
          (-1 : ℂ) * su3WeylIntegral
            (fun θ₁ θ₂ => ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ)) := by ring
    rw [hsub_eq, ← su3WeylIntegral_const_mul (-1 : ℂ)]
    rw [← su3WeylIntegral_add
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_su3CosTrace)))
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_const.mul continuous_su3CosTrace))))]
    congr 1
    ext θ₁ θ₂
    push_cast
    ring
  have hcont : Continuous (fun p : ℝ × ℝ =>
      ((Real.exp ((β / 3) * su3CosTrace p.1 p.2) -
        (1 + (β / 3) * su3CosTrace p.1 p.2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_su3CosTrace)).sub
      (continuous_const.add (continuous_const.mul continuous_su3CosTrace)))
  have hbd : ∀ θ₁ θ₂ : ℝ,
      ‖((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) -
        (1 + (β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ)‖ ≤ β ^ 2 := by
    intro θ₁ θ₂
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hC : |su3CosTrace θ₁ θ₂| ≤ 3 :=
      abs_le.mpr ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    have hx : |(β / 3) * su3CosTrace θ₁ θ₂| ≤ β := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hβ0 (by norm_num))]
      nlinarith
    have hexp := exp_linear_err_le (hx.trans hβ1)
    have hsq : ((β / 3) * su3CosTrace θ₁ θ₂) ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs ((β / 3) * su3CosTrace θ₁ θ₂), ← sq_abs β, abs_of_nonneg hβ0]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hβ0] using hx)
    exact hexp.trans hsq
  have hn := norm_su3WeylIntegral_le hcont hbd
  rw [← hsub, Complex.norm_real, Real.norm_eq_abs] at hn
  exact hn

theorem su3CharCoeff_one_zero_strong_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |su3CharCoeff 1 0 β - β / 6| ≤ 3 * β ^ 2 := by
  have hcoeff : (su3CharCoeff 1 0 β : ℂ) = su3WeylIntegral (fun θ₁ θ₂ =>
      ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) := by
    have h := (su3Weyl_boltzmann_eq_barsCreutz 1 0 β).symm
    have hhe : (fun θ₁ θ₂ : ℝ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) =
        fun θ₁ θ₂ : ℝ =>
          ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂) := by
      ext θ₁ θ₂; rw [← Complex.ofReal_exp]
    rwa [hhe] at h
  have hlin : ((β / 6 : ℝ) : ℂ) = su3WeylIntegral (fun θ₁ θ₂ =>
      ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) := by
    have heq : (fun θ₁ θ₂ : ℝ =>
        ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) =
        fun θ₁ θ₂ : ℝ => star (su3Char 1 0 θ₁ θ₂) * su3Char 0 0 θ₁ θ₂ +
          (β / 3 : ℂ) * ((su3CosTrace θ₁ θ₂ : ℂ) * star (su3Char 1 0 θ₁ θ₂)) := by
      ext θ₁ θ₂
      rw [su3Char_zero_zero]
      push_cast
      ring
    rw [heq, su3WeylIntegral_add ((continuous_su3Char 1 0).star.mul (continuous_su3Char 0 0))
        (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_su3CosTrace).mul
          (continuous_su3Char 1 0).star)),
      su3Weyl_orthonormal 1 0 0 0, su3WeylIntegral_const_mul, su3WeylIntegral_cosTrace_mul_fund]
    norm_num
    ring
  have hsub : ((su3CharCoeff 1 0 β - β / 6 : ℝ) : ℂ) = su3WeylIntegral (fun θ₁ θ₂ =>
      ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) -
        (1 + (β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) := by
    rw [Complex.ofReal_sub, hcoeff]
    have hsub_eq : su3WeylIntegral (fun θ₁ θ₂ =>
          ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) -
        su3WeylIntegral (fun θ₁ θ₂ =>
          ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) =
        su3WeylIntegral (fun θ₁ θ₂ =>
          ((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) +
          (-1 : ℂ) * su3WeylIntegral (fun θ₁ θ₂ =>
            ((1 + (β / 3) * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)) := by ring
    rw [hlin, hsub_eq, ← su3WeylIntegral_const_mul (-1 : ℂ)]
    rw [← su3WeylIntegral_add
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_su3CosTrace))).mul (continuous_su3Char 1 0).star)
      (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_const.mul continuous_su3CosTrace))).mul
        (continuous_su3Char 1 0).star))]
    congr 1
    ext θ₁ θ₂
    push_cast
    ring
  have hcont : Continuous (fun p : ℝ × ℝ =>
      ((Real.exp ((β / 3) * su3CosTrace p.1 p.2) -
        (1 + (β / 3) * su3CosTrace p.1 p.2) : ℝ) : ℂ) * star (su3Char 1 0 p.1 p.2)) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_su3CosTrace)).sub
      (continuous_const.add (continuous_const.mul continuous_su3CosTrace)))).mul
      (continuous_su3Char 1 0).star
  have hbd : ∀ θ₁ θ₂ : ℝ,
      ‖((Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) -
        (1 + (β / 3) * su3CosTrace θ₁ θ₂) : ℝ) : ℂ) * star (su3Char 1 0 θ₁ θ₂)‖ ≤ 3 * β ^ 2 := by
    intro θ₁ θ₂
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    have hC : |su3CosTrace θ₁ θ₂| ≤ 3 :=
      abs_le.mpr ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    have hx : |(β / 3) * su3CosTrace θ₁ θ₂| ≤ β := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hβ0 (by norm_num))]
      nlinarith
    have hexp := exp_linear_err_le (hx.trans hβ1)
    have hsq : ((β / 3) * su3CosTrace θ₁ θ₂) ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs ((β / 3) * su3CosTrace θ₁ θ₂), ← sq_abs β, abs_of_nonneg hβ0]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hβ0] using hx)
    have hchi : ‖su3Char 1 0 θ₁ θ₂‖ ≤ 3 := by
      simpa using norm_su3Char_le 1 0 θ₁ θ₂
    calc
      |Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) - (1 + (β / 3) * su3CosTrace θ₁ θ₂)| *
          ‖su3Char 1 0 θ₁ θ₂‖
          ≤ β ^ 2 * 3 := mul_le_mul (hexp.trans hsq) hchi (norm_nonneg _) (by positivity)
      _ = 3 * β ^ 2 := by ring
  have hn := norm_su3WeylIntegral_le hcont hbd
  rw [← hsub, Complex.norm_real, Real.norm_eq_abs] at hn
  exact hn

theorem su3CharRatio_one_zero_strong_bound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) :
    |su3CharRatio 1 0 β - β / 18| ≤ 2 * β ^ 2 := by
  have hβ1' : β ≤ 1 := hβ1.trans (by norm_num)
  have hz_bd := su3PlaqZ_strong_bound hβ0 hβ1'
  have hc_bd := su3CharCoeff_one_zero_strong_bound hβ0 hβ1'
  have hz_ge : (3 / 4 : ℝ) ≤ su3PlaqZ β := by
    have h1 := (abs_le.mp hz_bd).1
    have hb2 : β ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hz_pos : 0 < su3PlaqZ β := by linarith
  have hid : su3CharRatio 1 0 β - β / 18 =
      ((su3CharCoeff 1 0 β - β / 6) - (β / 6) * (su3PlaqZ β - 1)) / (3 * su3PlaqZ β) := by
    unfold su3CharRatio
    rw [irrepDim_one_zero]
    push_cast
    field_simp [hz_pos.ne']
    ring
  rw [hid, abs_div, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hz_pos)]
  have hnum : |(su3CharCoeff 1 0 β - β / 6) - (β / 6) * (su3PlaqZ β - 1)| ≤
      (37 / 12 : ℝ) * β ^ 2 := by
    calc
      |(su3CharCoeff 1 0 β - β / 6) - (β / 6) * (su3PlaqZ β - 1)|
          ≤ |su3CharCoeff 1 0 β - β / 6| + |(β / 6) * (su3PlaqZ β - 1)| := abs_sub _ _
      _ = |su3CharCoeff 1 0 β - β / 6| + (β / 6) * |su3PlaqZ β - 1| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg hβ0 (by norm_num))]
      _ ≤ 3 * β ^ 2 + (β / 6) * β ^ 2 := by
            nlinarith [abs_nonneg (su3PlaqZ β - 1)]
      _ ≤ 3 * β ^ 2 + (1 / 12 : ℝ) * β ^ 2 := by nlinarith [sq_nonneg β]
      _ = (37 / 12 : ℝ) * β ^ 2 := by ring
  calc
    |(su3CharCoeff 1 0 β - β / 6) - (β / 6) * (su3PlaqZ β - 1)| / (3 * su3PlaqZ β)
        ≤ ((37 / 12 : ℝ) * β ^ 2) / (3 * (3 / 4 : ℝ)) := by
          exact div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
    _ = (37 / 27 : ℝ) * β ^ 2 := by ring
    _ ≤ 2 * β ^ 2 := by linarith [sq_nonneg β]

theorem tendsto_su3CharRatio_one_zero_div_beta_zero :
    Filter.Tendsto (fun β : ℝ => su3CharRatio 1 0 β / β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 18 : ℝ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 3), by positivity, fun {β} hβ_gt hdist => ?_⟩
  have hβ0 : 0 < β := hβ_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hβ0] at hdist
  have hβ_half : β ≤ 1 / 2 := hdist.le.trans (min_le_left _ _)
  have hbd := su3CharRatio_one_zero_strong_bound hβ0.le hβ_half
  have hdiv : |su3CharRatio 1 0 β / β - 1 / 18| ≤ 2 * β := by
    have heq : su3CharRatio 1 0 β / β - 1 / 18 = (su3CharRatio 1 0 β - β / 18) / β := by
      field_simp [hβ0.ne']
    rw [heq, abs_div, abs_of_pos hβ0]
    calc
      |su3CharRatio 1 0 β - β / 18| / β ≤ (2 * β ^ 2) / β :=
          div_le_div_of_nonneg_right hbd hβ0.le
      _ = 2 * β := by field_simp [hβ0.ne']
  rw [Real.dist_eq]
  have hlt : 2 * β < ε := by
    have : β < ε / 3 := lt_of_lt_of_le hdist (min_le_right _ _)
    linarith
  exact lt_of_le_of_lt hdiv hlt

/-! ### Strict Monotonicity of `su3CharRatio 1 0` and Antitonicity of `su3StringTension 1 0` -/

private theorem su3PlaqZ_eq_real (β : ℝ) :
    su3PlaqZ β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
  unfold su3PlaqZ
  rw [su3CharCoeff_eq_real_weyl 0 0 β]
  simp [su3Char_zero_zero]

private theorem su3CharCoeff_one_zero_eq_cosTrace (β : ℝ) :
    su3CharCoeff 1 0 β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ *
          (su3CosTrace θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) := by
  have hsum_c : su3CharCoeff 1 0 β + su3CharCoeff 0 1 β = 2 * su3CharCoeff 1 0 β := by
    rw [su3CharCoeff_conj 0 1 β, two_mul]
  have hcos_re : ∀ θ₁ θ₂ : ℝ,
      (su3Char 1 0 θ₁ θ₂).re + (su3Char 0 1 θ₁ θ₂).re = 2 * su3CosTrace θ₁ θ₂ := fun θ₁ θ₂ => by
    have hre := congrArg Complex.re (su3CosTrace_eq_sum_chars θ₁ θ₂)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, Complex.add_re] at hre
    linarith
  let f₀ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)
  have hf₀_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2) :=
    continuous_su3VandermondeSq.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_su3CosTrace))
  have hf1_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2 * (su3Char 1 0 x.1 x.2).re) :=
    hf₀_cont.mul (Complex.continuous_re.comp (continuous_su3Char 1 0))
  have hf2_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2 * (su3Char 0 1 x.1 x.2).re) :=
    hf₀_cont.mul (Complex.continuous_re.comp (continuous_su3Char 0 1))
  have hint_sum : su3CharCoeff 1 0 β + su3CharCoeff 0 1 β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        f₀ θ₁ θ₂ * (2 * su3CosTrace θ₁ θ₂) := by
    rw [su3CharCoeff_eq_real_weyl 1 0 β, su3CharCoeff_eq_real_weyl 0 1 β, ← mul_add]
    congr 1
    have hc1 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
        f₀ θ₁ θ₂ * (su3Char 1 0 θ₁ θ₂).re) := continuous_intervalIntegral_pi hf1_cont
    have hc2 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
        f₀ θ₁ θ₂ * (su3Char 0 1 θ₁ θ₂).re) := continuous_intervalIntegral_pi hf2_cont
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun θ₁ _ => ?_
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun θ₂ _ => ?_
        rw [← mul_add, hcos_re θ₁ θ₂]
      · exact (hf1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (hf2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact hc1.intervalIntegrable _ _
    · exact hc2.intervalIntegrable _ _
  have h2 : su3CharCoeff 1 0 β = (1 / 2 : ℝ) * (su3CharCoeff 1 0 β + su3CharCoeff 0 1 β) := by
    rw [hsum_c]; ring
  rw [h2, hint_sum, mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  dsimp [f₀]
  ring

private theorem exp_cosTrace_slope_bound (β h θ₁ θ₂ : ℝ) (hh : h ≠ 0) (hh1 : |h| ≤ 1) :
    |(Real.exp (((β + h) / 3) * su3CosTrace θ₁ θ₂) -
        Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) / h| ≤
      Real.exp (|β| + 1) := by
  let c : ℝ := su3CosTrace θ₁ θ₂ / 3
  have hc_abs : |c| ≤ 1 := by
    have h3 : |su3CosTrace θ₁ θ₂| ≤ 3 :=
      abs_le.mpr ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    dsimp [c]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Real.exp (x * c)) (c * Real.exp (t * c)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x * c) (1 * c) t := (hasDerivAt_id t).mul_const c
    have h2 := HasDerivAt.comp t (Real.hasDerivAt_exp (t * c)) h1
    exact h2.congr_deriv (by ring)
  let φ : ℝ → ℝ := fun t => Real.exp (t * c)
  have hmvt : ∃ ξ : ℝ, ξ ∈ Set.Icc (min β (β + h)) (max β (β + h)) ∧
      (φ (β + h) - φ β) / h = c * Real.exp (ξ * c) := by
    by_cases hpos : 0 < h
    · rcases exists_hasDerivAt_eq_slope φ (fun t => c * Real.exp (t * c)) (by linarith : β < β + h)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_left_le hξ.1.le, le_max_of_le_right hξ.2.le⟩, ?_⟩
      rw [show β + h - β = h by ring] at hslope
      exact hslope.symm
    · have hlt : β + h < β := by linarith [lt_of_le_of_ne (le_of_not_gt hpos) hh]
      rcases exists_hasDerivAt_eq_slope φ (fun t => c * Real.exp (t * c)) hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_right_le hξ.1.le, le_max_of_le_left hξ.2.le⟩, ?_⟩
      have heq : (φ (β + h) - φ β) / h = (φ β - φ (β + h)) / (β - (β + h)) := by
        field_simp [hh]; ring
      rw [heq]
      exact hslope.symm
  rcases hmvt with ⟨ξ, hξ, hslope⟩
  have hφ1 : Real.exp (((β + h) / 3) * su3CosTrace θ₁ θ₂) = φ (β + h) := by
    dsimp [φ, c]; ring_nf
  have hφ2 : Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) = φ β := by
    dsimp [φ, c]; ring_nf
  rw [hφ1, hφ2, hslope, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hξ_abs : |ξ| ≤ |β| + 1 := by
    have hbh : |β + h| ≤ |β| + 1 := (abs_add_le β h).trans (by linarith)
    rw [abs_le] at hbh ⊢
    rcases abs_le.mp (le_rfl : |β| ≤ |β|) with ⟨hb1, hb2⟩
    exact ⟨(le_min (by linarith) hbh.1).trans hξ.1, hξ.2.trans (max_le (by linarith) hbh.2)⟩
  have hxc : ξ * c ≤ |β| + 1 := calc
    ξ * c ≤ |ξ * c| := le_abs_self _
    _ = |ξ| * |c| := abs_mul ξ c
    _ ≤ (|β| + 1) * 1 := mul_le_mul hξ_abs hc_abs (abs_nonneg c) (by positivity)
    _ = |β| + 1 := mul_one _
  calc
    |c| * Real.exp (ξ * c) ≤ 1 * Real.exp (ξ * c) :=
        mul_le_mul_of_nonneg_right hc_abs (Real.exp_nonneg _)
    _ = Real.exp (ξ * c) := one_mul _
    _ ≤ Real.exp (|β| + 1) := Real.exp_le_exp.mpr hxc

/-- Unnormalized second moment of `su3CosTrace` against `exp((β / 3) * su3CosTrace)` on `SU(3)`. -/
noncomputable def su3CosSqMoment (β : ℝ) : ℝ :=
  (6 * (2 * Real.pi) ^ 2)⁻¹ *
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ ^ 2 * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))

theorem hasDerivAt_su3CharCoeff_one_zero (β : ℝ) :
    HasDerivAt (su3CharCoeff 1 0) (su3CosSqMoment β / 3) β := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := hu.mono_right nhdsWithin_le_nhds
  have hu_ne : ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
    simpa [Filter.tendsto_principal] using hu.mono_right inf_le_right
  rcases Filter.eventually_atTop.mp hu_ne with ⟨N1, hN1⟩
  rcases (Metric.tendsto_atTop.mp hu_lim) 1 zero_lt_one with ⟨N2, hN2⟩
  let N : ℕ := max N1 N2
  have hN : ∀ n ≥ N, u n ≠ 0 ∧ |u n| ≤ 1 := fun n hn => by
    refine ⟨hN1 n (le_trans (le_max_left _ _) hn), ?_⟩
    have hd := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.le
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  let v : ℕ → ℝ := fun n => u (n + N)
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n => (hN (n + N) (by omega)).1
  have hv_le1 : ∀ n : ℕ, |v n| ≤ 1 := fun n => (hN (n + N) (by omega)).2
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) :=
    hu_lim.comp (Filter.tendsto_add_atTop_nat N)
  let g : ℕ → ℝ → ℝ → ℝ := fun n θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * su3CosTrace θ₁ θ₂ *
      ((Real.exp (((β + v n) / 3) * su3CosTrace θ₁ θ₂) -
          Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) / v n)
  let gLim : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * ((su3CosTrace θ₁ θ₂ ^ 2 / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))
  have hg_cont : ∀ n : ℕ, Continuous (fun x : ℝ × ℝ => g n x.1 x.2) := fun n => by
    dsimp [g]
    exact (continuous_su3VandermondeSq.mul continuous_su3CosTrace).mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))).div_const _)
  have hg_ptwise : ∀ θ₁ θ₂ : ℝ,
      Filter.Tendsto (fun n : ℕ => g n θ₁ θ₂) Filter.atTop (nhds (gLim θ₁ θ₂)) := fun θ₁ θ₂ => by
    let φ : ℝ → ℝ := fun t => Real.exp ((t / 3) * su3CosTrace θ₁ θ₂)
    have h1 : HasDerivAt (fun t : ℝ => (t / 3) * su3CosTrace θ₁ θ₂)
        (1 / 3 * su3CosTrace θ₁ θ₂) β :=
      ((hasDerivAt_id β).div_const 3).mul_const (su3CosTrace θ₁ θ₂)
    have hderiv : HasDerivAt (fun t : ℝ => Real.exp ((t / 3) * su3CosTrace θ₁ θ₂))
        ((su3CosTrace θ₁ θ₂ / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) β := by
      have h2 := HasDerivAt.comp β (Real.hasDerivAt_exp (β / 3 * su3CosTrace θ₁ θ₂)) h1
      exact h2.congr_deriv (by ring)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hvn : Filter.Tendsto v Filter.atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) :=
      Filter.tendsto_inf.mpr
        ⟨hv_lim, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hv_ne)⟩
    have hseq := (tendsto_const_nhds (x := su3VandermondeSq θ₁ θ₂ * su3CosTrace θ₁ θ₂)).mul
      (hslope.comp hvn)
    have hfn : (fun n : ℕ => g n θ₁ θ₂) =
        fun n : ℕ => (su3VandermondeSq θ₁ θ₂ * su3CosTrace θ₁ θ₂) *
          ((v n)⁻¹ • (φ (β + v n) - φ β)) := by
      ext n; dsimp [g, φ]; simp only [div_eq_inv_mul]
    have hlim_eq : (su3VandermondeSq θ₁ θ₂ * su3CosTrace θ₁ θ₂) *
        ((su3CosTrace θ₁ θ₂ / 3) * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) = gLim θ₁ θ₂ := by
      dsimp [gLim]; ring
    rw [hfn, ← hlim_eq]
    exact hseq
  let B : ℝ := 192 * Real.exp (|β| + 1)
  have hg_bound : ∀ n : ℕ, ∀ θ₁ θ₂ : ℝ, ‖g n θ₁ θ₂‖ ≤ B := fun n θ₁ θ₂ => by
    dsimp [g, B]
    have hC3 : |su3CosTrace θ₁ θ₂| ≤ 3 :=
      abs_le.mpr ⟨by linarith [su3CosTrace_ge_neg_three_halves θ₁ θ₂], su3CosTrace_le_three θ₁ θ₂⟩
    have hV64 : |su3VandermondeSq θ₁ θ₂| ≤ 64 := by
      rw [abs_of_nonneg (su3VandermondeSq_nonneg θ₁ θ₂)]
      unfold su3VandermondeSq
      have h1 := Real.sin_sq_le_one ((θ₁ - θ₂) / 2)
      have h2 := Real.sin_sq_le_one ((2 * θ₂ + θ₁) / 2)
      have h3 := Real.sin_sq_le_one ((2 * θ₁ + θ₂) / 2)
      have h12 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (Real.sin ((θ₁ - θ₂) / 2)),
          sq_nonneg (Real.sin ((2 * θ₂ + θ₁) / 2))]
      nlinarith [sq_nonneg (Real.sin ((2 * θ₁ + θ₂) / 2))]
    rw [abs_mul, abs_mul]
    have hVC : |su3VandermondeSq θ₁ θ₂| * |su3CosTrace θ₁ θ₂| ≤ 192 := by
      nlinarith [abs_nonneg (su3VandermondeSq θ₁ θ₂), abs_nonneg (su3CosTrace θ₁ θ₂)]
    exact mul_le_mul hVC (exp_cosTrace_slope_bound β (v n) θ₁ θ₂ (hv_ne n) (hv_le1 n))
      (abs_nonneg _) (by norm_num)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let G : ℕ → ℝ → ℝ := fun n θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, g n θ₁ θ₂
  let GLim : ℝ → ℝ := fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, gLim θ₁ θ₂
  have hG_ptwise : ∀ θ₁ : ℝ, Filter.Tendsto (fun n : ℕ => G n θ₁) Filter.atTop (nhds (GLim θ₁)) :=
    fun θ₁ => by
      dsimp [G, GLim]
      simp_rw [intervalIntegral.integral_of_le hpi]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => ((hg_cont n).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
        continuous_const.integrableOn_Ioc
        (fun n => Filter.Eventually.of_forall fun θ₂ => hg_bound n θ₁ θ₂)
        (Filter.Eventually.of_forall fun θ₂ => hg_ptwise θ₁ θ₂)
  have hG_bound : ∀ n : ℕ, ∀ θ₁ : ℝ, ‖G n θ₁‖ ≤ (2 * Real.pi) * B := fun n θ₁ => by
    dsimp [G]
    rw [intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, g n θ₁ θ₂‖
          ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖g n θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, B :=
          setIntegral_mono_on
            ((hg_cont n).comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc.norm
            continuous_const.integrableOn_Ioc measurableSet_Ioc fun θ₂ _ => hg_bound n θ₁ θ₂
      _ = (2 * Real.pi) * B := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  have hG_cont : ∀ n : ℕ, Continuous (G n) := fun n =>
    continuous_intervalIntegral_pi (hg_cont n)
  have houter :
      Filter.Tendsto (fun n : ℕ => ∫ θ₁ in (-Real.pi)..Real.pi, G n θ₁) Filter.atTop
        (nhds (∫ θ₁ in (-Real.pi)..Real.pi, GLim θ₁)) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 * Real.pi) * B)
      (fun n => (hG_cont n).aestronglyMeasurable.restrict)
      continuous_const.integrableOn_Ioc
      (fun n => Filter.Eventually.of_forall fun θ₁ => hG_bound n θ₁)
      (Filter.Eventually.of_forall fun θ₁ => hG_ptwise θ₁)
  have hlhs : (fun n : ℕ => (u (n + N))⁻¹ • (su3CharCoeff 1 0 (β + u (n + N)) -
      su3CharCoeff 1 0 β)) =
      fun n : ℕ => (6 * (2 * Real.pi) ^ 2)⁻¹ * ∫ θ₁ in (-Real.pi)..Real.pi, G n θ₁ := by
    ext n
    change (v n)⁻¹ * (su3CharCoeff 1 0 (β + v n) - su3CharCoeff 1 0 β) = _
    rw [su3CharCoeff_one_zero_eq_cosTrace (β + v n), su3CharCoeff_one_zero_eq_cosTrace β,
      ← mul_sub, ← mul_assoc, mul_comm (v n)⁻¹, mul_assoc]
    congr 1
    let f₁ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ * Real.exp (((β + v n) / 3) * su3CosTrace θ₁ θ₂))
    let f₂ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))
    have hf1_cont : Continuous (fun x : ℝ × ℝ => f₁ x.1 x.2) :=
      continuous_su3VandermondeSq.mul (continuous_su3CosTrace.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)))
    have hf2_cont : Continuous (fun x : ℝ × ℝ => f₂ x.1 x.2) :=
      continuous_su3VandermondeSq.mul (continuous_su3CosTrace.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)))
    have hc1 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, f₁ θ₁ θ₂) :=
      continuous_intervalIntegral_pi hf1_cont
    have hc2 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, f₂ θ₁ θ₂) :=
      continuous_intervalIntegral_pi hf2_cont
    rw [← intervalIntegral.integral_sub]
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₁ _ => ?_
      rw [← intervalIntegral.integral_sub]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ₂ _ => ?_
        dsimp [G, g, f₁, f₂]
        rw [div_eq_inv_mul]
        ring
      · exact (hf1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (hf2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact hc1.intervalIntegrable _ _
    · exact hc2.intervalIntegrable _ _
  have hrhs : su3CosSqMoment β / 3 = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, GLim θ₁ := by
    unfold su3CosSqMoment
    rw [div_eq_inv_mul, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₂ _ => ?_
    dsimp [gLim]
    ring
  have htend : Filter.Tendsto (fun n : ℕ => (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, G n θ₁) Filter.atTop (nhds (su3CosSqMoment β / 3)) := by
    rw [hrhs]
    exact tendsto_const_nhds.mul houter
  exact hlhs ▸ htend

private theorem su3CosTrace_third_pi :
    su3CosTrace (Real.pi / 3) (-(Real.pi / 3)) = 2 ∧
      0 < su3VandermondeSq (Real.pi / 3) (-(Real.pi / 3)) := by
  constructor
  · unfold su3CosTrace
    have hsum : Real.pi / 3 + -(Real.pi / 3) = 0 := by ring
    rw [hsum, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_three]
    norm_num
  · unfold su3VandermondeSq
    have h1 : (Real.pi / 3 - -(Real.pi / 3)) / 2 = Real.pi / 3 := by ring
    have h2 : (2 * -(Real.pi / 3) + Real.pi / 3) / 2 = -(Real.pi / 6) := by ring
    have h3 : (2 * (Real.pi / 3) + -(Real.pi / 3)) / 2 = Real.pi / 6 := by ring
    rw [h1, h2, h3, Real.sin_neg, neg_sq, Real.sin_pi_div_three, Real.sin_pi_div_six]
    norm_num

private theorem su3CosTrace_two_third_pi :
    su3CosTrace (2 * Real.pi / 3) (-(2 * Real.pi / 3)) = 0 ∧
      0 < su3VandermondeSq (2 * Real.pi / 3) (-(2 * Real.pi / 3)) := by
  constructor
  · unfold su3CosTrace
    have hsum : 2 * Real.pi / 3 + -(2 * Real.pi / 3) = 0 := by ring
    rw [hsum, Real.cos_neg, Real.cos_zero, show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · unfold su3VandermondeSq
    have h1 : (2 * Real.pi / 3 - -(2 * Real.pi / 3)) / 2 = 2 * Real.pi / 3 := by ring
    have h2 : (2 * -(2 * Real.pi / 3) + 2 * Real.pi / 3) / 2 = -(Real.pi / 3) := by ring
    have h3 : (2 * (2 * Real.pi / 3) + -(2 * Real.pi / 3)) / 2 = Real.pi / 3 := by ring
    rw [h1, h2, h3, Real.sin_neg, neg_sq, show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    positivity

theorem su3CharRatio_one_zero_hasDerivAt_pos (β : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (su3CharRatio 1 0) d β := by
  have hZ : HasDerivAt su3PlaqZ (su3CharCoeff 1 0 β / 3) β := hasDerivAt_su3PlaqZ β
  have hC : HasDerivAt (su3CharCoeff 1 0) (su3CosSqMoment β / 3) β :=
    hasDerivAt_su3CharCoeff_one_zero β
  have hZ3 : HasDerivAt (fun t => 3 * su3PlaqZ t) (3 * (su3CharCoeff 1 0 β / 3)) β :=
    hZ.const_mul 3
  have hZ_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hZ3_ne : 3 * su3PlaqZ β ≠ 0 := by positivity
  have hratio_fn : su3CharRatio 1 0 = fun t => su3CharCoeff 1 0 t / (3 * su3PlaqZ t) := by
    ext t; unfold su3CharRatio; rw [irrepDim_one_zero]; norm_num
  have hquot : HasDerivAt (fun t => su3CharCoeff 1 0 t / (3 * su3PlaqZ t))
      ((su3CosSqMoment β / 3 * (3 * su3PlaqZ β) -
        su3CharCoeff 1 0 β * (3 * (su3CharCoeff 1 0 β / 3))) / (3 * su3PlaqZ β) ^ 2) β :=
    hC.div hZ3 hZ3_ne
  rw [← hratio_fn] at hquot
  let μ : ℝ := su3CharCoeff 1 0 β / su3PlaqZ β
  let varI : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹ *
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
        (su3CosTrace θ₁ θ₂ - μ) ^ 2
  have hvar_eq : su3PlaqZ β * varI =
      su3CosSqMoment β * su3PlaqZ β - su3CharCoeff 1 0 β ^ 2 := by
    have hcont_f0 : Continuous (fun p : ℝ × ℝ =>
        su3VandermondeSq p.1 p.2 * Real.exp ((β / 3) * su3CosTrace p.1 p.2)) :=
      continuous_su3VandermondeSq.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))
    have hcont_f1 : Continuous (fun p : ℝ × ℝ =>
        su3VandermondeSq p.1 p.2 *
          (su3CosTrace p.1 p.2 * Real.exp ((β / 3) * su3CosTrace p.1 p.2))) :=
      continuous_su3VandermondeSq.mul (continuous_su3CosTrace.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)))
    have hcont_f2 : Continuous (fun p : ℝ × ℝ =>
        su3VandermondeSq p.1 p.2 * (su3CosTrace p.1 p.2 ^ 2 *
          Real.exp ((β / 3) * su3CosTrace p.1 p.2))) :=
      continuous_su3VandermondeSq.mul ((continuous_su3CosTrace.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace)))
    have hI_split : varI = su3CosSqMoment β - 2 * μ * su3CharCoeff 1 0 β + μ ^ 2 * su3PlaqZ β := by
      unfold varI su3CosSqMoment
      rw [su3CharCoeff_one_zero_eq_cosTrace β, su3PlaqZ_eq_real β]
      have hid : ∀ θ₁ θ₂ : ℝ,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
              (su3CosTrace θ₁ θ₂ - μ) ^ 2 =
            su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ ^ 2 *
                Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) -
              2 * μ * (su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ *
                Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) +
              μ ^ 2 * (su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) := by
        intro θ₁ θ₂; ring
      have hc0 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)) :=
        continuous_intervalIntegral_pi hcont_f0
      have hc1 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ *
            Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) :=
        continuous_intervalIntegral_pi hcont_f1
      have hc2 : Continuous (fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ ^ 2 *
            Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) :=
        continuous_intervalIntegral_pi hcont_f2
      calc
        (6 * (2 * Real.pi) ^ 2)⁻¹ *
            ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
              su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
                (su3CosTrace θ₁ θ₂ - μ) ^ 2
            = (6 * (2 * Real.pi) ^ 2)⁻¹ *
                ∫ θ₁ in (-Real.pi)..Real.pi,
                  ((∫ θ₂ in (-Real.pi)..Real.pi, su3VandermondeSq θ₁ θ₂ *
                      (su3CosTrace θ₁ θ₂ ^ 2 * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) -
                    2 * μ * (∫ θ₂ in (-Real.pi)..Real.pi, su3VandermondeSq θ₁ θ₂ *
                      (su3CosTrace θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) +
                    μ ^ 2 * (∫ θ₂ in (-Real.pi)..Real.pi, su3VandermondeSq θ₁ θ₂ *
                      Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) := by
              congr 1
              refine intervalIntegral.integral_congr fun θ₁ _ => ?_
              rw [← intervalIntegral.integral_const_mul (2 * μ),
                ← intervalIntegral.integral_const_mul (μ ^ 2),
                ← intervalIntegral.integral_sub,
                ← intervalIntegral.integral_add]
              · refine intervalIntegral.integral_congr fun θ₂ _ => hid θ₁ θ₂
              · exact ((hcont_f2.comp
                    (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).sub
                  (((hcont_f1.comp
                    (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _)
              · exact ((hcont_f0.comp
                  (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _
              · exact (hcont_f2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
              · exact ((hcont_f1.comp
                  (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _
        _ = (6 * (2 * Real.pi) ^ 2)⁻¹ *
              ((∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
                  su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ ^ 2 *
                    Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) -
                2 * μ * (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
                  su3VandermondeSq θ₁ θ₂ * (su3CosTrace θ₁ θ₂ *
                    Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) +
                μ ^ 2 * (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
                  su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂))) := by
              congr 1
              rw [← intervalIntegral.integral_const_mul (2 * μ),
                ← intervalIntegral.integral_const_mul (μ ^ 2),
                ← intervalIntegral.integral_sub,
                ← intervalIntegral.integral_add]
              · exact (hc2.intervalIntegrable _ _).sub ((hc1.intervalIntegrable _ _).const_mul _)
              · exact (hc0.intervalIntegrable _ _).const_mul _
              · exact hc2.intervalIntegrable _ _
              · exact (hc1.intervalIntegrable _ _).const_mul _
        _ = _ := by ring
    rw [hI_split]
    dsimp [μ]
    field_simp [hZ_pos.ne']
    ring
  have hvar_pos : 0 < varI := by
    unfold varI
    have hc_pos : 0 < (6 * (2 * Real.pi) ^ 2)⁻¹ := by positivity
    refine mul_pos hc_pos ?_
    have hcont : Continuous (fun p : ℝ × ℝ =>
        su3VandermondeSq p.1 p.2 * Real.exp ((β / 3) * su3CosTrace p.1 p.2) *
          (su3CosTrace p.1 p.2 - μ) ^ 2) :=
      ((continuous_su3VandermondeSq.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))).mul
        ((continuous_su3CosTrace.sub continuous_const).pow 2))
    have hnn : ∀ θ₁ θ₂ : ℝ,
        0 ≤ su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
          (su3CosTrace θ₁ θ₂ - μ) ^ 2 := fun θ₁ θ₂ =>
      mul_nonneg (mul_nonneg (su3VandermondeSq_nonneg _ _) (Real.exp_nonneg _)) (sq_nonneg _)
    have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
    by_cases hμ2 : μ = 2
    · have hpt := su3CosTrace_two_third_pi
      have hx : 2 * Real.pi / 3 ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hy : -(2 * Real.pi / 3) ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hval : 0 < su3VandermondeSq (2 * Real.pi / 3) (-(2 * Real.pi / 3)) *
          Real.exp ((β / 3) * su3CosTrace (2 * Real.pi / 3) (-(2 * Real.pi / 3))) *
          (su3CosTrace (2 * Real.pi / 3) (-(2 * Real.pi / 3)) - μ) ^ 2 := by
        rw [hpt.1, hμ2]
        exact mul_pos (mul_pos hpt.2 (Real.exp_pos _)) (by norm_num)
      exact box_double_integral_pos hpi hpi hcont hnn hx hy hval
    · have hpt := su3CosTrace_third_pi
      have hx : Real.pi / 3 ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hy : -(Real.pi / 3) ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hval : 0 < su3VandermondeSq (Real.pi / 3) (-(Real.pi / 3)) *
          Real.exp ((β / 3) * su3CosTrace (Real.pi / 3) (-(Real.pi / 3))) *
          (su3CosTrace (Real.pi / 3) (-(Real.pi / 3)) - μ) ^ 2 := by
        rw [hpt.1]
        have hsq : 0 < (2 - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ2))
        exact mul_pos (mul_pos hpt.2 (Real.exp_pos _)) hsq
      exact box_double_integral_pos hpi hpi hcont hnn hx hy hval
  have hderiv_eq : (su3CosSqMoment β / 3 * (3 * su3PlaqZ β) -
      su3CharCoeff 1 0 β * (3 * (su3CharCoeff 1 0 β / 3))) / (3 * su3PlaqZ β) ^ 2 =
      varI / (9 * su3PlaqZ β) := by
    have hnum : su3CosSqMoment β / 3 * (3 * su3PlaqZ β) -
        su3CharCoeff 1 0 β * (3 * (su3CharCoeff 1 0 β / 3)) = su3PlaqZ β * varI := by
      linarith [hvar_eq]
    rw [hnum]
    field_simp [hZ_pos.ne']
    ring
  refine ⟨varI / (9 * su3PlaqZ β), div_pos hvar_pos (by positivity), ?_⟩
  rwa [hderiv_eq] at hquot

theorem strictMono_su3CharRatio_one_zero : StrictMono (su3CharRatio 1 0) := by
  intro a b hab
  have hderiv : ∀ x : ℝ, HasDerivAt (su3CharRatio 1 0) (deriv (su3CharRatio 1 0) x) x := fun x => by
    rcases su3CharRatio_one_zero_hasDerivAt_pos x with ⟨d, _, hd⟩
    rwa [hd.deriv]
  have hmvt := exists_hasDerivAt_eq_slope (su3CharRatio 1 0) (deriv (su3CharRatio 1 0)) hab
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => hderiv x)
  rcases hmvt with ⟨c, _, hc⟩
  rcases su3CharRatio_one_zero_hasDerivAt_pos c with ⟨d, hd_pos, hdc⟩
  have hcd : deriv (su3CharRatio 1 0) c = d := hdc.deriv
  rw [hcd] at hc
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnum : 0 < (su3CharRatio 1 0 b - su3CharRatio 1 0 a) / (b - a) := by linarith
  have hdiff : 0 < su3CharRatio 1 0 b - su3CharRatio 1 0 a := by
    calc
      0 < (su3CharRatio 1 0 b - su3CharRatio 1 0 a) / (b - a) * (b - a) := mul_pos hnum hba
      _ = su3CharRatio 1 0 b - su3CharRatio 1 0 a := by field_simp [hba.ne']
  linarith

theorem strictAntiOn_su3StringTension_one_zero :
    StrictAntiOn (su3StringTension 1 0) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold su3StringTension
  have hua : 0 < su3CharRatio 1 0 a := su3CharRatio_pos ha
  have hub : 0 < su3CharRatio 1 0 b := su3CharRatio_pos hb
  have hlt : su3CharRatio 1 0 a < su3CharRatio 1 0 b := strictMono_su3CharRatio_one_zero hab
  have hlog : Real.log (su3CharRatio 1 0 a) < Real.log (su3CharRatio 1 0 b) :=
    Real.log_lt_log hua hlt
  linarith

end

end BotgeAnalysisLean
