/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Gaussian

/-!
# Continuum Limit, Monotonicity, and Strong/Weak Asymptotics (`thm:su3-continuum-limit`)

Proves the weak-coupling continuum limit `lim_{β → ∞} β · σ_{p,q}(β) = 3 · C₂(p, q)` and Casimir
scaling ratio `lim_{β → ∞} σ_{p,q}(β) / σ_{1,0}(β) = C₂(p, q) / C₂(1, 0)` for every `SU(3)`
irrep `(p, q)` via rescaled 2D Weyl dominated convergence and Gaussian moment scaling
`I₁(1/3) = 12 I₀(1/3)`, then bundles strong coupling, strict monotonicity, and weak-coupling
continuum asymptotics into `thm_su3_continuum_limit`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Real Weyl Integral and Rescaled Change-of-Variables Helpers -/

private theorem continuous_comp_div_sqrt {α : Type*} [TopologicalSpace α]
    {g : ℝ × ℝ → α} (hg : Continuous g) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => g (p.1 / Real.sqrt c, p.2 / Real.sqrt c)) :=
  hg.comp ((continuous_fst.div_const (Real.sqrt c)).prodMk
    (continuous_snd.div_const (Real.sqrt c)))

private theorem su3PlaqZ_eq_real (β : ℝ) :
    su3PlaqZ β =
      (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
  have h := su3CharCoeff_eq_real_weyl 0 0 β
  simp only [su3Char_zero_zero, Complex.one_re, mul_one] at h
  exact h

private theorem rescaled_weyl_shift {F : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b) :
    (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ * Real.exp ((b / 3) * su3CosTrace θ₁ θ₂) * F θ₁ θ₂) =
      Real.exp b * (b⁻¹ *
        ∫ u₁ in (-(Real.pi * Real.sqrt b))..(Real.pi * Real.sqrt b),
          ∫ u₂ in (-(Real.pi * Real.sqrt b))..(Real.pi * Real.sqrt b),
            su3VandermondeSq (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
              F (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
              Real.exp ((b / 3) *
                (su3CosTrace (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) - 3))) := by
  have hrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hrt_ne : Real.sqrt b ≠ 0 := hrt_pos.ne'
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  let R : ℝ := Real.pi * Real.sqrt b
  have hexp_shift : ∀ θ₁ θ₂ : ℝ,
      su3VandermondeSq θ₁ θ₂ * Real.exp ((b / 3) * su3CosTrace θ₁ θ₂) * F θ₁ θ₂ =
        Real.exp b * (su3VandermondeSq θ₁ θ₂ * F θ₁ θ₂ *
          Real.exp ((b / 3) * (su3CosTrace θ₁ θ₂ - 3))) := fun θ₁ θ₂ => by
    have hexp : Real.exp ((b / 3) * su3CosTrace θ₁ θ₂) =
        Real.exp b * Real.exp ((b / 3) * (su3CosTrace θ₁ θ₂ - 3)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  simp_rw [hexp_shift, intervalIntegral.integral_const_mul]
  congr 1
  have hcomp_inner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ * F θ₁ θ₂ *
          Real.exp ((b / 3) * (su3CosTrace θ₁ θ₂ - 3))) =
      (Real.sqrt b)⁻¹ *
        ∫ u₂ in (-R)..R,
          su3VandermondeSq θ₁ (u₂ / Real.sqrt b) * F θ₁ (u₂ / Real.sqrt b) *
            Real.exp ((b / 3) * (su3CosTrace θ₁ (u₂ / Real.sqrt b) - 3)) := fun θ₁ => by
    let g₁ : ℝ → ℝ := fun u₂ => su3VandermondeSq θ₁ (u₂ / Real.sqrt b) *
      F θ₁ (u₂ / Real.sqrt b) * Real.exp ((b / 3) * (su3CosTrace θ₁ (u₂ / Real.sqrt b) - 3))
    have hcomp := intervalIntegral.integral_comp_mul_left g₁ hrt_ne (a := -Real.pi) (b := Real.pi)
    have hlo : Real.sqrt b * (-Real.pi) = -R := by dsimp [R]; ring
    have hhi : Real.sqrt b * Real.pi = R := by dsimp [R]; ring
    rw [hlo, hhi, smul_eq_mul] at hcomp
    have hsub :
        (fun θ₂ : ℝ => su3VandermondeSq θ₁ θ₂ * F θ₁ θ₂ *
          Real.exp ((b / 3) * (su3CosTrace θ₁ θ₂ - 3))) =
        fun θ₂ : ℝ => g₁ (Real.sqrt b * θ₂) := by
      ext θ₂
      dsimp only [g₁]
      rw [mul_div_cancel_left₀ _ hrt_ne]
    rw [hsub, hcomp]
  simp_rw [hcomp_inner, intervalIntegral.integral_const_mul]
  have hcomp_outer :
      (∫ θ₁ in (-Real.pi)..Real.pi, ∫ u₂ in (-R)..R,
        su3VandermondeSq θ₁ (u₂ / Real.sqrt b) * F θ₁ (u₂ / Real.sqrt b) *
          Real.exp ((b / 3) * (su3CosTrace θ₁ (u₂ / Real.sqrt b) - 3))) =
      (Real.sqrt b)⁻¹ *
        ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
          su3VandermondeSq (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
            F (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
            Real.exp ((b / 3) *
              (su3CosTrace (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) - 3)) := by
    let g₂ : ℝ → ℝ := fun u₁ => ∫ u₂ in (-R)..R,
      su3VandermondeSq (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
        F (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) *
        Real.exp ((b / 3) * (su3CosTrace (u₁ / Real.sqrt b) (u₂ / Real.sqrt b) - 3))
    have hcomp := intervalIntegral.integral_comp_mul_left g₂ hrt_ne (a := -Real.pi) (b := Real.pi)
    have hlo : Real.sqrt b * (-Real.pi) = -R := by dsimp [R]; ring
    have hhi : Real.sqrt b * Real.pi = R := by dsimp [R]; ring
    rw [hlo, hhi, smul_eq_mul] at hcomp
    have hsub :
        (fun θ₁ : ℝ => ∫ u₂ in (-R)..R,
          su3VandermondeSq θ₁ (u₂ / Real.sqrt b) * F θ₁ (u₂ / Real.sqrt b) *
            Real.exp ((b / 3) * (su3CosTrace θ₁ (u₂ / Real.sqrt b) - 3))) =
        fun θ₁ : ℝ => g₂ (Real.sqrt b * θ₁) := by
      ext θ₁
      dsimp only [g₂]
      simp [mul_div_cancel_left₀ _ hrt_ne]
    rw [hsub, hcomp]
  rw [hcomp_outer, ← mul_assoc, ← mul_inv, ← sq, hsq]

/-! ### Weak-Coupling Rescaled Pointwise Limits -/

private theorem tendsto_sin_div_self :
    Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
  have hd := Real.hasDerivAt_sin 0
  rw [Real.cos_zero] at hd
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simpa [Real.sin_zero, div_eq_inv_mul] using hs

private theorem tendsto_vandermondeSq_rescaled (u₁ u₂ : ℝ) :
    Filter.Tendsto
      (fun β : ℝ => β ^ 3 * su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))
      Filter.atTop (nhds (su3Sextic u₁ u₂)) := by
  let a : ℝ := (u₁ - u₂) / 2
  let b : ℝ := (2 * u₂ + u₁) / 2
  let c : ℝ := (2 * u₁ + u₂) / 2
  have hsinc : ∀ k : ℝ,
      Filter.Tendsto (fun β : ℝ => k * (if k = 0 then (1 : ℝ) else
        Real.sin (k / Real.sqrt β) / (k / Real.sqrt β)))
        Filter.atTop (nhds k) := fun k => by
    by_cases hk : k = 0
    · simp [hk]
    · have hinv : Filter.Tendsto (fun β : ℝ => k / Real.sqrt β) Filter.atTop
          (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop) ?_
        refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => ?_
        exact Set.mem_compl_singleton_iff.mpr (div_ne_zero hk (Real.sqrt_pos.mpr hβ).ne')
      have hs := (tendsto_sin_div_self.comp hinv).const_mul k
      have hev_eq : ∀ᶠ β : ℝ in Filter.atTop,
          k * (if k = 0 then (1 : ℝ) else Real.sin (k / Real.sqrt β) / (k / Real.sqrt β)) =
            k * (Real.sin (k / Real.sqrt β) / (k / Real.sqrt β)) :=
        Filter.Eventually.of_forall fun _ => by simp [hk]
      exact (hs.congr' (hev_eq.mono fun _ h => h.symm)).trans (by simp)
  have hprod := (((hsinc a).pow 2).mul ((hsinc b).pow 2)).mul ((hsinc c).pow 2)
  have hlim : a ^ 2 * b ^ 2 * c ^ 2 = (1 / 64 : ℝ) * su3Sextic u₁ u₂ := by
    dsimp [a, b, c, su3Sextic]; ring
  have h64 : Filter.Tendsto
      (fun β : ℝ => β ^ 3 * su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))
      Filter.atTop (nhds (64 * (a ^ 2 * b ^ 2 * c ^ 2))) :=
    (hprod.const_mul 64).congr' ?_
  · rw [hlim, show (64 : ℝ) * ((1 / 64 : ℝ) * su3Sextic u₁ u₂) = su3Sextic u₁ u₂ by ring] at h64
    exact h64
  · refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => ?_
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    have hrt_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    dsimp only
    unfold su3VandermondeSq
    have h1 : (u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2 = a / Real.sqrt β := by
      dsimp [a]; ring
    have h2 : (2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2 = b / Real.sqrt β := by
      dsimp [b]; ring
    have h3 : (2 * (u₁ / Real.sqrt β) + u₂ / Real.sqrt β) / 2 = c / Real.sqrt β := by
      dsimp [c]; ring
    have hrt6 : β ^ 3 = (Real.sqrt β) ^ 2 * (Real.sqrt β) ^ 2 * (Real.sqrt β) ^ 2 := by
      rw [hsq]; ring
    rw [h1, h2, h3]
    by_cases ha : a = 0 <;> by_cases hb0 : b = 0 <;> by_cases hc : c = 0
    · simp only [ha, hb0, hc, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [ha, hb0, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [ha, hc, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [ha, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [hb0, hc, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [hb0, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [hc, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_mul, ↓reduceIte]
    · simp only [ha, hb0, hc, ↓reduceIte]
      rw [hrt6]
      field_simp [hrt_ne, ha, hb0, hc]

private theorem tendsto_cosTrace_rescaled_arg {bn : ℕ → ℝ} (hbn_pos : ∀ n, 0 < bn n)
    (hbn_lim : Filter.Tendsto bn Filter.atTop Filter.atTop) (u₁ u₂ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n))
        (u₂ / Real.sqrt (bn n)) - 3))
      Filter.atTop (nhds (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂)) := by
  rcases su3Char_small_angle 1 0 with ⟨M, _, hM⟩
  have hzero : Filter.Tendsto (fun n : ℕ =>
      (M / 3) * (|u₁| + |u₂|) ^ 3 / Real.sqrt (bn n)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hbn_lim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
  have hbn_nn : 0 ≤ bn n := (hbn_pos n).le
  have hre : (su3Char 1 0 (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re =
      su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) := by
    have hsum := congrArg Complex.re (su3CosTrace_eq_sum_chars
      (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have h3c : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [hhalf, su3Char_zero_one, su3Char_one_zero, h3c] at hsum
    simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re] at hsum
    rw [su3Char_one_zero, h3c, Complex.re_ofReal_mul]
    linarith
  have hm := hM (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))
  have hm_re : |su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) -
      (3 - su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))| ≤
      M * (|u₁ / Real.sqrt (bn n)| + |u₂ / Real.sqrt (bn n)|) ^ 3 := by
    have h1 := Complex.abs_re_le_norm (su3Char 1 0 (u₁ / Real.sqrt (bn n))
      (u₂ / Real.sqrt (bn n)) -
      (((3 : ℝ) - 3 * (4 / 3 : ℝ) / 4 * su3QuadForm (u₁ / Real.sqrt (bn n))
        (u₂ / Real.sqrt (bn n)) : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, irrepDim_one_zero,
      irrepCasimir_one_zero, hre] at hm h1
    have heq : (3 : ℝ) - (3 : ℝ) * (4 / 3 : ℝ) / 4 *
        su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) =
        3 - su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) := by ring
    rw [← heq]
    exact h1.trans (by simpa [irrepDim_one_zero, irrepCasimir_one_zero] using hm)
  have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
  have hsq : Real.sqrt (bn n) ^ 2 = bn n := Real.sq_sqrt hbn_nn
  have hq_sc : (bn n / 3) * su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) =
      (1 / 3 : ℝ) * su3QuadForm u₁ u₂ := by
    have hd1 : u₁ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₁ := div_eq_inv_mul _ _
    have hd2 : u₂ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₂ := div_eq_inv_mul _ _
    rw [hd1, hd2, su3QuadForm_scale, inv_pow, hsq]
    field_simp [(hbn_pos n).ne']
  have hid : (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3) -
      (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂) =
      (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) -
        (3 - su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))) := by
    calc
      (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3) -
          (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂)
          = (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3) +
              (1 / 3 : ℝ) * su3QuadForm u₁ u₂ := by ring
      _ = (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3) +
              (bn n / 3) * su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) := by
            rw [hq_sc]
      _ = _ := by ring
  rw [Real.norm_eq_abs, hid, abs_mul, abs_of_nonneg (div_nonneg hbn_nn (by norm_num))]
  have hr3 : (|u₁ / Real.sqrt (bn n)| + |u₂ / Real.sqrt (bn n)|) ^ 3 =
      (|u₁| + |u₂|) ^ 3 / (bn n * Real.sqrt (bn n)) := by
    rw [abs_div, abs_div, abs_of_pos hrt_pos, ← add_div, div_pow,
      show Real.sqrt (bn n) ^ 3 = bn n * Real.sqrt (bn n) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq]]
  calc
    bn n / 3 * |su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) -
        (3 - su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))|
        ≤ (bn n / 3) * (M * ((|u₁| + |u₂|) ^ 3 / (bn n * Real.sqrt (bn n)))) := by
          rw [← hr3]
          exact mul_le_mul_of_nonneg_left hm_re (div_nonneg hbn_nn (by norm_num))
    _ = (M / 3) * (|u₁| + |u₂|) ^ 3 / Real.sqrt (bn n) := by
          field_simp [(hbn_pos n).ne', hrt_pos.ne']

/-! ### Rescaled Plaquette Partition Function and Character Defect Limits (`β → ∞`) -/

theorem tendsto_su3PlaqZ_rescaled :
    Filter.Tendsto (fun β : ℝ => β ^ 4 * (Real.exp (-β) * su3PlaqZ β))
      Filter.atTop (nhds ((6 * (2 * Real.pi) ^ 2)⁻¹ * su3GaussI0 (1 / 3))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro b hb
  rcases Filter.eventually_atTop.mp (hb.eventually (Filter.eventually_gt_atTop (1 : ℝ))) with
    ⟨N, hN⟩
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  let bn : ℕ → ℝ := fun n => b (n + N)
  have hbn_gt1 : ∀ n : ℕ, 1 < bn n := fun n => hN (n + N) (by omega)
  have hbn_pos : ∀ n : ℕ, 0 < bn n := fun n => lt_trans zero_lt_one (hbn_gt1 n)
  have hbn_lim : Filter.Tendsto bn Filter.atTop Filter.atTop :=
    hb.comp (Filter.tendsto_add_atTop_nat N)
  let f : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
    bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
      Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3))
  let H : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
    if u₁ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n)) ∧
        u₂ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n))
    then f n u₁ u₂ else 0
  let HLim : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    su3Sextic u₁ u₂ * Real.exp (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂)
  have hf_cont : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => f n p.1 p.2) := fun n => by
    dsimp [f]
    have hsc : Continuous (fun p : ℝ × ℝ => (p.1 / Real.sqrt (bn n), p.2 / Real.sqrt (bn n))) :=
      (continuous_fst.div_const (Real.sqrt (bn n))).prodMk
        (continuous_snd.div_const (Real.sqrt (bn n)))
    exact (continuous_const.mul (continuous_su3VandermondeSq.comp hsc)).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_su3CosTrace.comp hsc).sub continuous_const)))
  have h_eq : (fun n : ℕ => bn n ^ 4 * (Real.exp (-bn n) * su3PlaqZ (bn n))) =
      fun n : ℕ => (6 * (2 * Real.pi) ^ 2)⁻¹ * ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ := by
    ext n
    have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
    let R : ℝ := Real.pi * Real.sqrt (bn n)
    have hleR : -R ≤ R := by dsimp [R]; nlinarith [Real.pi_pos, hrt_pos]
    have hbox : (∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R, f n u₁ u₂) =
        ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ :=
      double_box_eq_indicator hleR
    rw [← hbox, su3PlaqZ_eq_real]
    have hshift := rescaled_weyl_shift (F := fun _ _ => (1 : ℝ)) (hbn_pos n)
    simp only [mul_one] at hshift
    rw [hshift]
    have hexp_cancel : Real.exp (-bn n) * Real.exp (bn n) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpull_b3 :
        ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R, f n u₁ u₂ =
          bn n ^ 3 * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
            su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
              Real.exp ((bn n / 3) *
                (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)) := by
      dsimp [f]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hpull_b3]
    have hb_ne : bn n ≠ 0 := (hbn_pos n).ne'
    calc
      bn n ^ 4 * (Real.exp (-bn n) * ((6 * (2 * Real.pi) ^ 2)⁻¹ *
          (Real.exp (bn n) * ((bn n)⁻¹ * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
            su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
              Real.exp ((bn n / 3) *
                (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3))))))
          = (6 * (2 * Real.pi) ^ 2)⁻¹ * ((Real.exp (-bn n) * Real.exp (bn n)) *
              ((bn n ^ 4 * (bn n)⁻¹) * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
                su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
                  Real.exp ((bn n / 3) *
                    (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)))) := by
            ring
      _ = (6 * (2 * Real.pi) ^ 2)⁻¹ * (bn n ^ 3 * _) := by
            rw [hexp_cancel, one_mul, show bn n ^ 4 * (bn n)⁻¹ = bn n ^ 3 by field_simp [hb_ne]]
  change Filter.Tendsto (fun n : ℕ => bn n ^ 4 * (Real.exp (-bn n) * su3PlaqZ (bn n)))
    Filter.atTop (nhds ((6 * (2 * Real.pi) ^ 2)⁻¹ * su3GaussI0 (1 / 3)))
  rw [h_eq]
  refine Filter.Tendsto.const_mul ((6 * (2 * Real.pi) ^ 2)⁻¹) ?_
  have hc_pos : 0 < 2 / (3 * Real.pi ^ 2) := by positivity
  refine separable_gaussian_dominated_tendsto (A := 1024) hc_pos 6
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable (hf_cont n)).1)
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable (hf_cont n)).2)
    (fun n u₁ u₂ => ?_) (fun u₁ u₂ => ?_)
  · by_cases hmem :
        u₁ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n)) ∧
        u₂ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n))
    · have hbn_nn : 0 ≤ bn n := (hbn_pos n).le
      have hnn : 0 ≤ f n u₁ u₂ := by
        dsimp [f]
        exact mul_nonneg (mul_nonneg (pow_nonneg hbn_nn 3) (su3VandermondeSq_nonneg _ _))
          (Real.exp_pos _).le
      dsimp only [H]
      split_ifs
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
      have hsq : Real.sqrt (bn n) ^ 2 = bn n := Real.sq_sqrt hbn_nn
      have hbox1 : |u₁ / Real.sqrt (bn n)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos, abs_le]
        exact ⟨by linarith [hmem.1.1], hmem.1.2⟩
      have hbox2 : |u₂ / Real.sqrt (bn n)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos, abs_le]
        exact ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have htrace := three_sub_su3CosTrace_ge_on_box hbox1 hbox2
      have hV : bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) ≤
          su3Sextic u₁ u₂ := by
        calc
          bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))
              ≤ bn n ^ 3 * su3Sextic (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) :=
                mul_le_mul_of_nonneg_left (su3VandermondeSq_le_su3Sextic _ _) (pow_nonneg hbn_nn 3)
          _ = bn n ^ 3 * ((Real.sqrt (bn n))⁻¹ ^ 6 * su3Sextic u₁ u₂) := by
                have hd1 : u₁ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₁ := div_eq_inv_mul _ _
                have hd2 : u₂ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₂ := div_eq_inv_mul _ _
                rw [hd1, hd2, su3Sextic_scale]
          _ = su3Sextic u₁ u₂ := by
                rw [inv_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq]
                field_simp [(hbn_pos n).ne']
      have hexp :
          Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n))
              (u₂ / Real.sqrt (bn n)) - 3)) ≤
            Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
              Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hsum_sq : (u₁ / Real.sqrt (bn n)) ^ 2 + (u₂ / Real.sqrt (bn n)) ^ 2 =
            (u₁ ^ 2 + u₂ ^ 2) / bn n := by
          rw [div_pow, div_pow, hsq]; ring
        rw [hsum_sq] at htrace
        have hbn_ne : bn n ≠ 0 := (hbn_pos n).ne'
        have hmul := mul_le_mul_of_nonneg_left htrace
          (div_nonneg hbn_nn (by norm_num : (0 : ℝ) ≤ 3))
        calc
          (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)
              = -(bn n / 3) *
                  (3 - su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))) := by
                ring
          _ ≤ -(bn n / 3) * ((2 / Real.pi ^ 2) * ((u₁ ^ 2 + u₂ ^ 2) / bn n)) := by linarith
          _ = -(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2 + -(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2 := by
                field_simp [hbn_ne]; ring
      have h6 := su3Sextic_le_pow_sum u₁ u₂
      dsimp [f]
      calc
        bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
            Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n))
              (u₂ / Real.sqrt (bn n)) - 3))
            ≤ su3Sextic u₁ u₂ *
                (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                  Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) :=
              mul_le_mul hV hexp (Real.exp_pos _).le (su3Sextic_nonneg _ _)
        _ ≤ (1024 * (|u₁| ^ 6 + |u₂| ^ 6)) *
              (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = 1024 * (|u₁| ^ 6 + |u₂| ^ 6) *
              (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) := by ring
    · dsimp only [H]
      split_ifs
      rw [norm_zero]
      positivity
  · have hV_lim : Filter.Tendsto
        (fun n : ℕ => bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))
        Filter.atTop (nhds (su3Sextic u₁ u₂)) :=
      (tendsto_vandermondeSq_rescaled u₁ u₂).comp hbn_lim
    have harg_lim := tendsto_cosTrace_rescaled_arg hbn_pos hbn_lim u₁ u₂
    have hf_lim : Filter.Tendsto (fun n : ℕ => f n u₁ u₂) Filter.atTop (nhds (HLim u₁ u₂)) :=
      hV_lim.mul (Real.continuous_exp.continuousAt.tendsto.comp harg_lim)
    have hRs_lim : Filter.Tendsto (fun n : ℕ => Real.pi * Real.sqrt (bn n))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos (Real.tendsto_sqrt_atTop.comp hbn_lim)
    have h1 := eventually_mem_Ioc_of_tendsto hRs_lim u₁
    have h2 := eventually_mem_Ioc_of_tendsto hRs_lim u₂
    have hev : ∀ᶠ n : ℕ in Filter.atTop, H n u₁ u₂ = f n u₁ u₂ :=
      (h1.and h2).mono fun n ⟨hn1, hn2⟩ => by
        dsimp only [H]
        split_ifs
        rfl
    exact hf_lim.congr' (hev.mono fun _ h => h.symm)

theorem tendsto_su3Defect_rescaled (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ =>
        β ^ 5 * (Real.exp (-β) * (su3PlaqZ β - su3CharCoeff p q β / (irrepDim p q : ℝ))))
      Filter.atTop
      (nhds ((6 * (2 * Real.pi) ^ 2)⁻¹ * (irrepCasimir p q / 4) * su3GaussI1 (1 / 3))) := by
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  rw [Filter.tendsto_iff_seq_tendsto]
  intro b hb
  rcases Filter.eventually_atTop.mp (hb.eventually (Filter.eventually_gt_atTop (1 : ℝ))) with
    ⟨N, hN⟩
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  let bn : ℕ → ℝ := fun n => b (n + N)
  have hbn_gt1 : ∀ n : ℕ, 1 < bn n := fun n => hN (n + N) (by omega)
  have hbn_pos : ∀ n : ℕ, 0 < bn n := fun n => lt_trans zero_lt_one (hbn_gt1 n)
  have hbn_lim : Filter.Tendsto bn Filter.atTop Filter.atTop :=
    hb.comp (Filter.tendsto_add_atTop_nat N)
  let f : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
    (bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))) *
      (bn n * (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
        (irrepDim p q : ℝ))) *
      Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3))
  let H : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
    if u₁ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n)) ∧
        u₂ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n))
    then f n u₁ u₂ else 0
  let HLim : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    (irrepCasimir p q / 4) *
      (su3Sextic u₁ u₂ * su3QuadForm u₁ u₂ * Real.exp (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂))
  have hf_cont : ∀ n : ℕ, Continuous (fun p' : ℝ × ℝ => f n p'.1 p'.2) := fun n => by
    dsimp [f]
    have hc1 : Continuous (fun p' : ℝ × ℝ =>
        bn n ^ 3 * su3VandermondeSq (p'.1 / Real.sqrt (bn n)) (p'.2 / Real.sqrt (bn n))) :=
      continuous_const.mul (continuous_comp_div_sqrt continuous_su3VandermondeSq (bn n))
    have hc2 : Continuous (fun p' : ℝ × ℝ => bn n * (1 -
        (su3Char p q (p'.1 / Real.sqrt (bn n)) (p'.2 / Real.sqrt (bn n))).re /
          (irrepDim p q : ℝ))) :=
      continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp
        (continuous_comp_div_sqrt (continuous_su3Char p q) (bn n))).div_const _))
    have hc3 : Continuous (fun p' : ℝ × ℝ => Real.exp ((bn n / 3) *
        (su3CosTrace (p'.1 / Real.sqrt (bn n)) (p'.2 / Real.sqrt (bn n)) - 3))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_comp_div_sqrt continuous_su3CosTrace (bn n)).sub continuous_const))
    exact (hc1.mul hc2).mul hc3
  have h_eq : (fun n : ℕ => bn n ^ 5 * (Real.exp (-bn n) *
      (su3PlaqZ (bn n) - su3CharCoeff p q (bn n) / (irrepDim p q : ℝ)))) =
      fun n : ℕ => (6 * (2 * Real.pi) ^ 2)⁻¹ * ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ := by
    ext n
    have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
    let c₀ : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹
    let g0 : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      su3VandermondeSq θ₁ θ₂ * Real.exp ((bn n / 3) * su3CosTrace θ₁ θ₂)
    let g1 : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
      (su3VandermondeSq θ₁ θ₂ * Real.exp ((bn n / 3) * su3CosTrace θ₁ θ₂)) *
        (su3Char p q θ₁ θ₂).re
    have hg0_c : Continuous (fun p' : ℝ × ℝ => g0 p'.1 p'.2) :=
      continuous_su3VandermondeSq.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))
    have hg1_c : Continuous (fun p' : ℝ × ℝ => g1 p'.1 p'.2) :=
      hg0_c.mul (Complex.continuous_re.comp (continuous_su3Char p q))
    have hdiff_int : su3PlaqZ (bn n) - su3CharCoeff p q (bn n) / (irrepDim p q : ℝ) =
        c₀ * ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((bn n / 3) * su3CosTrace θ₁ θ₂) *
            (1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)) := by
      rw [su3PlaqZ_eq_real, su3CharCoeff_eq_real_weyl]
      dsimp [c₀]
      rw [show ∀ A B : ℝ, (6 * (2 * Real.pi) ^ 2)⁻¹ * A -
            ((6 * (2 * Real.pi) ^ 2)⁻¹ * B) / (irrepDim p q : ℝ) =
            (6 * (2 * Real.pi) ^ 2)⁻¹ * (A - (irrepDim p q : ℝ)⁻¹ * B) by intro A B; ring]
      congr 1
      have hc0 := continuous_intervalIntegral_pi hg0_c
      have hc1 := continuous_intervalIntegral_pi hg1_c
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ₁ _ => ?_
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun θ₂ _ => ?_
          ring
        · exact (hg0_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        · exact ((hg1_c.comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _
      · exact hc0.intervalIntegrable _ _
      · exact (hc1.intervalIntegrable _ _).const_mul _
    rw [hdiff_int]
    let R : ℝ := Real.pi * Real.sqrt (bn n)
    have hleR : -R ≤ R := by dsimp [R]; nlinarith [Real.pi_pos, hrt_pos]
    have hbox : (∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R, f n u₁ u₂) =
        ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ :=
      double_box_eq_indicator hleR
    rw [← hbox]
    have hshift := rescaled_weyl_shift
      (F := fun θ₁ θ₂ => 1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)) (hbn_pos n)
    rw [hshift]
    have hexp_cancel : Real.exp (-bn n) * Real.exp (bn n) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpull_b4 :
        ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R, f n u₁ u₂ =
          bn n ^ 4 * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
            su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
              (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
                (irrepDim p q : ℝ)) *
              Real.exp ((bn n / 3) *
                (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)) := by
      have hfn : ∀ u₁ u₂ : ℝ, f n u₁ u₂ = bn n ^ 4 *
          (su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
            (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
              (irrepDim p q : ℝ)) *
            Real.exp ((bn n / 3) *
              (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3))) := fun u₁ u₂ => by
        dsimp [f]; ring
      simp_rw [hfn, intervalIntegral.integral_const_mul]
    rw [hpull_b4]
    have hb_ne : bn n ≠ 0 := (hbn_pos n).ne'
    dsimp [c₀]
    calc
      bn n ^ 5 * (Real.exp (-bn n) * ((6 * (2 * Real.pi) ^ 2)⁻¹ *
          (Real.exp (bn n) * ((bn n)⁻¹ * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
            su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
              (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
                (irrepDim p q : ℝ)) *
              Real.exp ((bn n / 3) *
                (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3))))))
          = (6 * (2 * Real.pi) ^ 2)⁻¹ * ((Real.exp (-bn n) * Real.exp (bn n)) *
              ((bn n ^ 5 * (bn n)⁻¹) * ∫ u₁ in (-R)..R, ∫ u₂ in (-R)..R,
                su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
                  (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
                    (irrepDim p q : ℝ)) *
                  Real.exp ((bn n / 3) *
                    (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)))) := by
            ring
      _ = (6 * (2 * Real.pi) ^ 2)⁻¹ * (bn n ^ 4 * _) := by
            rw [hexp_cancel, one_mul, show bn n ^ 5 * (bn n)⁻¹ = bn n ^ 4 by field_simp [hb_ne]]
  change Filter.Tendsto (fun n : ℕ => bn n ^ 5 * (Real.exp (-bn n) *
      (su3PlaqZ (bn n) - su3CharCoeff p q (bn n) / (irrepDim p q : ℝ))))
    Filter.atTop
    (nhds ((6 * (2 * Real.pi) ^ 2)⁻¹ * (irrepCasimir p q / 4) * su3GaussI1 (1 / 3)))
  rw [h_eq]
  have hconst_pull : ((6 * (2 * Real.pi) ^ 2)⁻¹ * (irrepCasimir p q / 4) * su3GaussI1 (1 / 3)) =
      (6 * (2 * Real.pi) ^ 2)⁻¹ * ∫ u₁ : ℝ, ∫ u₂ : ℝ, HLim u₁ u₂ := by
    rw [mul_assoc]
    congr 1
    dsimp [HLim]
    unfold su3GaussI1
    simp_rw [integral_const_mul]
  rw [hconst_pull]
  refine Filter.Tendsto.const_mul ((6 * (2 * Real.pi) ^ 2)⁻¹) ?_
  rcases su3Char_re_diff_le_quad p q with ⟨K, hK_nn, hK⟩
  have hc_pos : 0 < 2 / (3 * Real.pi ^ 2) := by positivity
  refine separable_gaussian_dominated_tendsto (A := 2048 * K) hc_pos 8
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable (hf_cont n)).1)
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable (hf_cont n)).2)
    (fun n u₁ u₂ => ?_) (fun u₁ u₂ => ?_)
  · by_cases hmem :
        u₁ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n)) ∧
        u₂ ∈ Set.Ioc (-(Real.pi * Real.sqrt (bn n))) (Real.pi * Real.sqrt (bn n))
    · have hbn_nn : 0 ≤ bn n := (hbn_pos n).le
      dsimp only [H]
      split_ifs
      rw [Real.norm_eq_abs]
      have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
      have hsq : Real.sqrt (bn n) ^ 2 = bn n := Real.sq_sqrt hbn_nn
      have hbox1 : |u₁ / Real.sqrt (bn n)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos, abs_le]
        exact ⟨by linarith [hmem.1.1], hmem.1.2⟩
      have hbox2 : |u₂ / Real.sqrt (bn n)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos, abs_le]
        exact ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have htrace := three_sub_su3CosTrace_ge_on_box hbox1 hbox2
      have hV : bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) ≤
          su3Sextic u₁ u₂ := by
        calc
          bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))
              ≤ bn n ^ 3 * su3Sextic (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) :=
                mul_le_mul_of_nonneg_left (su3VandermondeSq_le_su3Sextic _ _) (pow_nonneg hbn_nn 3)
          _ = bn n ^ 3 * ((Real.sqrt (bn n))⁻¹ ^ 6 * su3Sextic u₁ u₂) := by
                have hd1 : u₁ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₁ := div_eq_inv_mul _ _
                have hd2 : u₂ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₂ := div_eq_inv_mul _ _
                rw [hd1, hd2, su3Sextic_scale]
          _ = su3Sextic u₁ u₂ := by
                rw [inv_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq]
                field_simp [(hbn_pos n).ne']
      have hK_bd : |bn n * (1 - (su3Char p q (u₁ / Real.sqrt (bn n))
          (u₂ / Real.sqrt (bn n))).re / (irrepDim p q : ℝ))| ≤ K * (u₁ ^ 2 + u₂ ^ 2) := by
        rw [abs_mul, abs_of_pos (hbn_pos n)]
        have h1 := hK (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))
        have hsum_sq : (u₁ / Real.sqrt (bn n)) ^ 2 + (u₂ / Real.sqrt (bn n)) ^ 2 =
            (u₁ ^ 2 + u₂ ^ 2) / bn n := by
          rw [div_pow, div_pow, hsq]; ring
        rw [hsum_sq] at h1
        calc
          bn n * |1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
              (irrepDim p q : ℝ)|
              ≤ bn n * (K * ((u₁ ^ 2 + u₂ ^ 2) / bn n)) :=
                mul_le_mul_of_nonneg_left h1 hbn_nn
          _ = K * (u₁ ^ 2 + u₂ ^ 2) := by field_simp [(hbn_pos n).ne']
      have hexp :
          Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n))
              (u₂ / Real.sqrt (bn n)) - 3)) ≤
            Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
              Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hsum_sq : (u₁ / Real.sqrt (bn n)) ^ 2 + (u₂ / Real.sqrt (bn n)) ^ 2 =
            (u₁ ^ 2 + u₂ ^ 2) / bn n := by
          rw [div_pow, div_pow, hsq]; ring
        rw [hsum_sq] at htrace
        have hbn_ne : bn n ≠ 0 := (hbn_pos n).ne'
        have hmul := mul_le_mul_of_nonneg_left htrace
          (div_nonneg hbn_nn (by norm_num : (0 : ℝ) ≤ 3))
        calc
          (bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) - 3)
              = -(bn n / 3) *
                  (3 - su3CosTrace (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))) := by
                ring
          _ ≤ -(bn n / 3) * ((2 / Real.pi ^ 2) * ((u₁ ^ 2 + u₂ ^ 2) / bn n)) := by linarith
          _ = -(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2 + -(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2 := by
                field_simp [hbn_ne]; ring
      have h8 := su3Sextic_mul_sum_sq_le u₁ u₂
      dsimp [f]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hbn_nn 3) (su3VandermondeSq_nonneg _ _)),
        abs_of_pos (Real.exp_pos _)]
      calc
        bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) *
            |bn n * (1 - (su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re /
              (irrepDim p q : ℝ))| *
            Real.exp ((bn n / 3) * (su3CosTrace (u₁ / Real.sqrt (bn n))
              (u₂ / Real.sqrt (bn n)) - 3))
            ≤ su3Sextic u₁ u₂ * (K * (u₁ ^ 2 + u₂ ^ 2)) *
                (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                  Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) := by
              refine mul_le_mul (mul_le_mul hV hK_bd (abs_nonneg _) (su3Sextic_nonneg _ _))
                hexp (Real.exp_pos _).le
                (mul_nonneg (su3Sextic_nonneg _ _) (mul_nonneg hK_nn (by positivity)))
        _ = K * (su3Sextic u₁ u₂ * (u₁ ^ 2 + u₂ ^ 2)) *
              (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) := by ring
        _ ≤ K * (2048 * (|u₁| ^ 8 + |u₂| ^ 8)) *
              (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hK_nn)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = (2048 * K) * (|u₁| ^ 8 + |u₂| ^ 8) *
              (Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₁ ^ 2) *
                Real.exp (-(2 / (3 * Real.pi ^ 2)) * u₂ ^ 2)) := by ring
    · dsimp only [H]
      split_ifs
      rw [norm_zero]
      positivity
  · rcases su3Char_small_angle p q with ⟨Mp, _, hMp⟩
    have hV_lim : Filter.Tendsto
        (fun n : ℕ => bn n ^ 3 * su3VandermondeSq (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))
        Filter.atTop (nhds (su3Sextic u₁ u₂)) :=
      (tendsto_vandermondeSq_rescaled u₁ u₂).comp hbn_lim
    have hD_lim : Filter.Tendsto
        (fun n : ℕ => bn n * (1 - (su3Char p q (u₁ / Real.sqrt (bn n))
          (u₂ / Real.sqrt (bn n))).re / (irrepDim p q : ℝ)))
        Filter.atTop (nhds ((irrepCasimir p q / 4) * su3QuadForm u₁ u₂)) := by
      have hzero : Filter.Tendsto (fun n : ℕ =>
          (Mp / (irrepDim p q : ℝ)) * (|u₁| + |u₂|) ^ 3 / Real.sqrt (bn n)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hbn_lim)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hzero
      have hrt_pos : 0 < Real.sqrt (bn n) := Real.sqrt_pos.mpr (hbn_pos n)
      have hsq : Real.sqrt (bn n) ^ 2 = bn n := Real.sq_sqrt (hbn_pos n).le
      have hm := hMp (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))
      have hm_re : |(su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re -
          ((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
            su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))| ≤
          Mp * (|u₁ / Real.sqrt (bn n)| + |u₂ / Real.sqrt (bn n)|) ^ 3 := by
        have h1 := Complex.abs_re_le_norm (su3Char p q (u₁ / Real.sqrt (bn n))
          (u₂ / Real.sqrt (bn n)) -
          (((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
            su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) : ℝ) : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        exact h1.trans hm
      have hq_sc : bn n * su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)) =
          su3QuadForm u₁ u₂ := by
        have hd1 : u₁ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₁ := div_eq_inv_mul _ _
        have hd2 : u₂ / Real.sqrt (bn n) = (Real.sqrt (bn n))⁻¹ * u₂ := div_eq_inv_mul _ _
        rw [hd1, hd2, su3QuadForm_scale, inv_pow, hsq]
        field_simp [(hbn_pos n).ne']
      have hid : bn n * (1 - (su3Char p q (u₁ / Real.sqrt (bn n))
            (u₂ / Real.sqrt (bn n))).re / (irrepDim p q : ℝ)) -
          (irrepCasimir p q / 4) * su3QuadForm u₁ u₂ =
          -(bn n / (irrepDim p q : ℝ)) *
            ((su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re -
              ((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
                su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))) := by
        rw [← hq_sc]
        field_simp [hd_pos.ne']
        ring
      rw [Real.norm_eq_abs, hid, abs_mul, abs_neg,
        abs_of_pos (div_pos (hbn_pos n) hd_pos)]
      have hr3 : (|u₁ / Real.sqrt (bn n)| + |u₂ / Real.sqrt (bn n)|) ^ 3 =
          (|u₁| + |u₂|) ^ 3 / (bn n * Real.sqrt (bn n)) := by
        rw [abs_div, abs_div, abs_of_pos hrt_pos, ← add_div, div_pow,
          show Real.sqrt (bn n) ^ 3 = bn n * Real.sqrt (bn n) by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq]]
      calc
        bn n / (irrepDim p q : ℝ) *
            |(su3Char p q (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n))).re -
              ((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
                su3QuadForm (u₁ / Real.sqrt (bn n)) (u₂ / Real.sqrt (bn n)))|
            ≤ (bn n / (irrepDim p q : ℝ)) *
                (Mp * ((|u₁| + |u₂|) ^ 3 / (bn n * Real.sqrt (bn n)))) := by
              rw [← hr3]
              exact mul_le_mul_of_nonneg_left hm_re (div_nonneg (hbn_pos n).le hd_pos.le)
        _ = (Mp / (irrepDim p q : ℝ)) * (|u₁| + |u₂|) ^ 3 / Real.sqrt (bn n) := by
              field_simp [(hbn_pos n).ne', hrt_pos.ne', hd_pos.ne']
    have harg_lim := tendsto_cosTrace_rescaled_arg hbn_pos hbn_lim u₁ u₂
    have hf_lim : Filter.Tendsto (fun n : ℕ => f n u₁ u₂) Filter.atTop (nhds (HLim u₁ u₂)) := by
      have h1 := ((hV_lim.mul hD_lim).mul (Real.continuous_exp.continuousAt.tendsto.comp harg_lim))
      have hlim_eq : su3Sextic u₁ u₂ * ((irrepCasimir p q / 4) * su3QuadForm u₁ u₂) *
          Real.exp (-(1 / 3 : ℝ) * su3QuadForm u₁ u₂) = HLim u₁ u₂ := by
        dsimp [HLim]; ring
      rwa [hlim_eq] at h1
    have hRs_lim : Filter.Tendsto (fun n : ℕ => Real.pi * Real.sqrt (bn n))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos (Real.tendsto_sqrt_atTop.comp hbn_lim)
    have h1 := eventually_mem_Ioc_of_tendsto hRs_lim u₁
    have h2 := eventually_mem_Ioc_of_tendsto hRs_lim u₂
    have hev : ∀ᶠ n : ℕ in Filter.atTop, H n u₁ u₂ = f n u₁ u₂ :=
      (h1.and h2).mono fun n ⟨hn1, hn2⟩ => by
        dsimp only [H]
        split_ifs
        rfl
    exact hf_lim.congr' (hev.mono fun _ h => h.symm)

theorem tendsto_beta_mul_one_sub_su3CharRatio (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ => β * (1 - su3CharRatio p q β))
      Filter.atTop (nhds (3 * irrepCasimir p q)) := by
  have hI0_pos : 0 < (6 * (2 * Real.pi) ^ 2)⁻¹ * su3GaussI0 (1 / 3) :=
    mul_pos (by positivity) (su3GaussI0_pos (by norm_num))
  have hdiv := (tendsto_su3Defect_rescaled p q).div tendsto_su3PlaqZ_rescaled hI0_pos.ne'
  have hlim_val : (6 * (2 * Real.pi) ^ 2)⁻¹ * (irrepCasimir p q / 4) * su3GaussI1 (1 / 3) /
      ((6 * (2 * Real.pi) ^ 2)⁻¹ * su3GaussI0 (1 / 3)) = 3 * irrepCasimir p q := by
    rw [su3GaussI1_eq_twelve_mul_su3GaussI0]
    have hc_ne : (6 * (2 * Real.pi) ^ 2)⁻¹ ≠ 0 := by positivity
    have hi_ne : su3GaussI0 (1 / 3) ≠ 0 := (su3GaussI0_pos (by norm_num)).ne'
    field_simp [hc_ne, hi_ne]
    ring
  rw [hlim_val] at hdiv
  refine hdiv.congr' ?_
  refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => ?_
  simp only [Pi.div_apply]
  have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  have hexp_ne : Real.exp (-β) ≠ 0 := (Real.exp_pos (-β)).ne'
  have hd_ne : (irrepDim p q : ℝ) ≠ 0 := by
    have : 0 < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
    exact this.ne'
  unfold su3CharRatio
  field_simp [hβ.ne', hz_ne, hexp_ne, hd_ne]

theorem tendsto_beta_mul_su3StringTension (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ => β * su3StringTension p q β)
      Filter.atTop (nhds (3 * irrepCasimir p q)) := by
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩
    simp [su3StringTension, su3CharRatio_zero_zero, irrepCasimir_zero_zero]
  · have hpq' : p ≠ 0 ∨ q ≠ 0 := not_and_or.mp hpq
    have hlog_deriv : Filter.Tendsto (fun x : ℝ => (-Real.log (1 - x)) / x)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hlog : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) 1 0 := by
        have hl := (h1.log (by norm_num)).neg
        convert hl using 1
        norm_num
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hlog
      simpa [Real.log_one, div_eq_inv_mul] using hs
    have hone_sub_lim : Filter.Tendsto (fun β : ℝ => 1 - su3CharRatio p q β)
        Filter.atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hzero : Filter.Tendsto (fun β : ℝ => (β * (1 - su3CharRatio p q β)) / β)
            Filter.atTop (nhds 0) :=
          (tendsto_beta_mul_one_sub_su3CharRatio p q).div_atTop Filter.tendsto_id
        refine hzero.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => ?_)
        field_simp [hβ.ne']
      · exact Filter.Eventually.of_forall fun β =>
          Set.mem_compl_singleton_iff.mpr (by linarith [su3CharRatio_lt_one hpq' β])
    have hcomp := (hlog_deriv.comp hone_sub_lim).mul (tendsto_beta_mul_one_sub_su3CharRatio p q)
    rw [one_mul] at hcomp
    refine hcomp.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β _ => ?_)
    have hlt : su3CharRatio p q β < 1 := su3CharRatio_lt_one hpq' β
    have hne : 1 - su3CharRatio p q β ≠ 0 := by linarith
    unfold su3StringTension
    simp only [Function.comp_def, sub_sub_cancel]
    field_simp [hne]

theorem tendsto_su3StringTension_div {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    Filter.Tendsto (fun β : ℝ => su3StringTension p q β / su3StringTension 1 0 β)
      Filter.atTop (nhds (irrepCasimir p q / irrepCasimir 1 0)) := by
  have _ := hpq
  have h1 := tendsto_beta_mul_su3StringTension p q
  have h2 := tendsto_beta_mul_su3StringTension 1 0
  have h3c2_ne : (3 * irrepCasimir 1 0 : ℝ) ≠ 0 := by
    rw [irrepCasimir_one_zero]; norm_num
  have hdiv := h1.div h2 h3c2_ne
  have hrat : (3 * irrepCasimir p q) / (3 * irrepCasimir 1 0) =
      irrepCasimir p q / irrepCasimir 1 0 := by ring
  rw [hrat] at hdiv
  refine hdiv.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun β hβ => ?_)
  simp only [Pi.div_apply]
  field_simp [hβ.ne']

/-! ### Bundled Paper Theorem (`thm:su3-continuum-limit`) -/

/-- Bundled `thm:su3-continuum-limit` theorem. -/
theorem thm_su3_continuum_limit {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / 2 → |su3CharRatio 1 0 β - β / 18| ≤ 2 * β ^ 2) ∧
      Filter.Tendsto (fun β : ℝ => su3CharRatio 1 0 β / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 18 : ℝ)) ∧
      StrictMono (su3CharRatio 1 0) ∧
      StrictAntiOn (su3StringTension 1 0) (Set.Ioi 0) ∧
      Filter.Tendsto (fun β : ℝ => β * su3StringTension p q β)
        Filter.atTop (nhds (3 * irrepCasimir p q)) ∧
      Filter.Tendsto (fun β : ℝ => su3StringTension p q β / su3StringTension 1 0 β)
        Filter.atTop (nhds (irrepCasimir p q / irrepCasimir 1 0)) :=
  ⟨fun h0 h1 => su3CharRatio_one_zero_strong_bound h0 h1,
    tendsto_su3CharRatio_one_zero_div_beta_zero,
    strictMono_su3CharRatio_one_zero,
    strictAntiOn_su3StringTension_one_zero,
    tendsto_beta_mul_su3StringTension p q,
    tendsto_su3StringTension_div hpq⟩

end

end BotgeAnalysisLean
