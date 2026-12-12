/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3ContinuumTorusBounds

/-!
# Continuum 2D Yang-Mills Torus Limit, General `(p, q)` Strong Coupling, and Finite-Torus Creutz

Proves:
1. Migdal-Witten continuum 2D Yang-Mills limit on `T²`: for all `τ > 0`,
   `lim_{A → ∞} su3TorusRatio A (A / τ) = ∑' r, exp (-3 * C₂(r.1, r.2) * τ)`.
2. General `(p, q)` strong-coupling asymptotics as `β → 0⁺`:
   `c_{p,q}(β) / (β / 6)^{p+q} → 1 / (p! q!)`,
   `u_{p,q}(β) / (β / 6)^{p+q} → 1 / (d_{p,q} p! q!)`,
   and strong-coupling degree scaling `σ_{p,q}(β) / σ_{1,0}(β) → p + q`.
3. Finite-torus Creutz ratio convergence:
   `lim_{T' → ∞} su3TorusCreutzRatio L R T' β = L * σ_{1,0}(β)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Part D: Two-Regime Dominating Bound & Migdal-Witten 2D YM Limit -/

private theorem regime1_exponential_bound
    {β₀ MZ : ℝ} (hβ₀ : 1 ≤ β₀) (hMZ : 0 < MZ)
    (hZ : ∀ {β : ℝ}, β₀ ≤ β → β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (p q : ℕ) {β : ℝ}, β₀ ≤ β →
      (p + q : ℝ) ≤ 32 * Real.sqrt β →
      su3CharRatio p q β ≤ Real.exp (-c₁ * irrepCasimir p q / β) := by
  let K : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / MZ
  have hK_pos : 0 < K := by positivity
  let sMin : ℝ := (1 / 128 : ℝ) ^ 2 * (1 / 64 : ℝ) ^ 2 * (1 / 32 : ℝ) ^ 2
  let qMin : ℝ := (1 / 64 : ℝ) ^ 2
  let area : ℝ := (1 / 32 - 1 / 64 : ℝ) * (1 / 128 : ℝ)
  let c₁ : ℝ := K * sMin * qMin * (1 / Real.pi ^ 2) * area
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, fun p q {β} hβ hle => ?_⟩
  have hβ1 : 1 ≤ β := hβ₀.trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hbox := one_sub_su3CharRatio_box_lb hβ1 (hZ hβ) hMZ
    (a := 1 / 64) (b := 1 / 32) (c := 0) (d := 1 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p q
  have hpt : ∀ u₁ ∈ Set.Icc (1 / 64 : ℝ) (1 / 32), ∀ u₂ ∈ Set.Icc (0 : ℝ) (1 / 128),
      (sMin * qMin * (1 / Real.pi ^ 2) * irrepCasimir p q / β) ≤
        su3Sextic u₁ u₂ *
          (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂
    have hsex : sMin ≤ su3Sextic u₁ u₂ := by
      unfold su3Sextic
      have ha : (1 / 128 : ℝ) ≤ u₁ - u₂ := by linarith [hu₁.1, hu₂.2]
      have hb : (1 / 64 : ℝ) ≤ 2 * u₂ + u₁ := by linarith [hu₁.1, hu₂.1]
      have hc : (1 / 32 : ℝ) ≤ 2 * u₁ + u₂ := by linarith [hu₁.1, hu₂.1]
      have ha2 : (1 / 128 : ℝ) ^ 2 ≤ (u₁ - u₂) ^ 2 := by nlinarith
      have hb2 : (1 / 64 : ℝ) ^ 2 ≤ (2 * u₂ + u₁) ^ 2 := by nlinarith
      have hc2 : (1 / 32 : ℝ) ^ 2 ≤ (2 * u₁ + u₂) ^ 2 := by nlinarith
      have hm12 := mul_le_mul ha2 hb2 (by positivity) (by positivity)
      exact mul_le_mul hm12 hc2 (by positivity) (by positivity)
    have hq_lb : qMin ≤ su3QuadForm u₁ u₂ := by
      unfold su3QuadForm
      dsimp [qMin]
      nlinarith [hu₁.1, hu₂.1]
    have hphase_pi : ∀ w ∈ gtFinset p q,
        |gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)| ≤ Real.pi := fun w hw => by
      have habs := abs_gtPhase_le p q hw (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)
      have hu12 :
          |u₁ / Real.sqrt β| + |u₂ / Real.sqrt β| ≤ (5 / 128 : ℝ) / Real.sqrt β := by
        rw [abs_div, abs_div, abs_of_pos hrt_pos, ← add_div,
          abs_of_nonneg (by linarith [hu₁.1]), abs_of_nonneg hu₂.1]
        exact div_le_div_of_nonneg_right (by linarith [hu₁.2, hu₂.2]) hrt_pos.le
      calc
        |gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)|
            ≤ (p + q : ℝ) * ((5 / 128 : ℝ) / Real.sqrt β) :=
              habs.trans (mul_le_mul_of_nonneg_left hu12 (by positivity))
        _ ≤ (32 * Real.sqrt β) * ((5 / 128 : ℝ) / Real.sqrt β) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 5 / 4 := by field_simp [hrt_pos.ne']; ring
        _ ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hchar_lb : (1 / Real.pi ^ 2) * (irrepCasimir p q / β) * su3QuadForm u₁ u₂ ≤
        1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ) := by
      have hre : (1 - (su3Char p q (u₁ / Real.sqrt β)
          (u₂ / Real.sqrt β)).re / (irrepDim p q : ℝ)) * (irrepDim p q : ℝ) =
          (irrepDim p q : ℝ) -
            (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re := by
        field_simp [hd_pos.ne']
      rw [← mul_le_mul_iff_left₀ hd_pos, hre, irrepDim_sub_su3Char_re_eq_gt_sum]
      calc
        ((1 / Real.pi ^ 2) * (irrepCasimir p q / β) * su3QuadForm u₁ u₂) * (irrepDim p q : ℝ)
            = (2 / Real.pi ^ 2) * (((irrepDim p q : ℝ) * irrepCasimir p q / 2) *
                su3QuadForm (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) := by
              rw [show u₁ / Real.sqrt β = (Real.sqrt β)⁻¹ * u₁ by ring,
                show u₂ / Real.sqrt β = (Real.sqrt β)⁻¹ * u₂ by ring,
                su3QuadForm_scale, inv_pow, hsq]
              ring
        _ = (2 / Real.pi ^ 2) * ∑ w ∈ gtFinset p q,
              gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) ^ 2 := by
              rw [gt_second_moment_eq_casimir]
        _ = ∑ w ∈ gtFinset p q,
              (2 / Real.pi ^ 2) * gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) ^ 2 :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ w ∈ gtFinset p q,
              (1 - Real.cos (gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))) :=
              Finset.sum_le_sum fun w hw => one_sub_cos_ge_on_box (hphase_pi w hw)
    have hcas_nn : 0 ≤ irrepCasimir p q := irrepCasimir_nonneg p q
    calc
      sMin * qMin * (1 / Real.pi ^ 2) * irrepCasimir p q / β
          = sMin * (qMin * ((1 / Real.pi ^ 2) * (irrepCasimir p q / β))) := by ring
      _ ≤ sMin * (su3QuadForm u₁ u₂ *
            ((1 / Real.pi ^ 2) * (irrepCasimir p q / β))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hq_lb (by positivity)) (by positivity)
      _ = sMin * ((1 / Real.pi ^ 2) * (irrepCasimir p q / β) * su3QuadForm u₁ u₂) := by ring
      _ ≤ su3Sextic u₁ u₂ *
            (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
              (irrepDim p q : ℝ)) :=
            mul_le_mul hsex hchar_lb (by positivity) (by positivity)
  have hint_lb : area * (sMin * qMin * (1 / Real.pi ^ 2) * irrepCasimir p q / β) ≤
      ∫ u₁ in (1 / 64 : ℝ)..(1 / 32), ∫ u₂ in (0 : ℝ)..(1 / 128), su3Sextic u₁ u₂ *
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ)) := by
    have hsc : Continuous (fun r : ℝ × ℝ => (r.1 / Real.sqrt β, r.2 / Real.sqrt β)) :=
      (continuous_fst.div_const (Real.sqrt β)).prodMk (continuous_snd.div_const (Real.sqrt β))
    have hh_u : Continuous (fun r : ℝ × ℝ => su3Sextic r.1 r.2 *
        (1 - (su3Char p q (r.1 / Real.sqrt β) (r.2 / Real.sqrt β)).re /
          (irrepDim p q : ℝ))) :=
      continuous_su3Sextic.mul (continuous_const.sub
        ((Complex.continuous_re.comp ((continuous_su3Char p q).comp hsc)).div_const _))
    let C : ℝ := sMin * qMin * (1 / Real.pi ^ 2) * irrepCasimir p q / β
    have hconst : ∫ u₁ in (1 / 64 : ℝ)..(1 / 32), ∫ _u₂ in (0 : ℝ)..(1 / 128), C =
        area * C := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [area]; ring
    rw [← hconst]
    have hc_right : Continuous (fun u₁ : ℝ => ∫ u₂ in (0 : ℝ)..(1 / 128),
        su3Sextic u₁ u₂ * (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_u 0 (1 / 128)
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable (1 / 64) (1 / 32))
      (hc_right.intervalIntegrable (1 / 64) (1 / 32)) fun u₁ hu₁ => ?_
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable 0 (1 / 128))
      ((hh_u.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (1 / 128))
      fun u₂ hu₂ => hpt u₁ hu₁ u₂ hu₂
  have h1_sub : c₁ * irrepCasimir p q / β ≤ 1 - su3CharRatio p q β := by
    have hk := mul_le_mul_of_nonneg_left hint_lb hK_pos.le
    have hrew : K * (area * (sMin * qMin * (1 / Real.pi ^ 2) * irrepCasimir p q / β)) =
        c₁ * irrepCasimir p q / β := by
      dsimp [c₁, K]; ring
    have hKrew : (6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / MZ = K := rfl
    rw [hKrew] at hbox
    exact (hrew ▸ hk).trans hbox
  have hexp := Real.add_one_le_exp (-(c₁ * irrepCasimir p q / β))
  have hneg : -(c₁ * irrepCasimir p q / β) = -c₁ * irrepCasimir p q / β := by ring
  rw [hneg] at hexp
  linarith

private theorem osc_interval_lb {ω φ : ℝ} (hω : 8 ≤ |ω|) :
    (1 / 4 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..(1 : ℝ), (1 - Real.cos (ω * x + φ)) := by
  have hω_ne : ω ≠ 0 := by intro h; rw [h, abs_zero] at hω; norm_num at hω
  let F : ℝ → ℝ := fun x => x - Real.sin (ω * x + φ) / ω
  have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt F (1 - Real.cos (ω * x + φ)) x := fun x _ => by
    have hlin : HasDerivAt (fun t : ℝ => ω * t + φ) ω x := by
      simpa using ((hasDerivAt_id x).const_mul ω).add_const φ
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * t + φ) / ω)
        (Real.cos (ω * x + φ)) x := by
      have hd := ((Real.hasDerivAt_sin (ω * x + φ)).comp x hlin).div_const ω
      exact hd.congr_deriv (by field_simp [hω_ne])
    exact (hasDerivAt_id x).sub hsin
  have hint : IntervalIntegrable (fun x : ℝ => 1 - Real.cos (ω * x + φ)) volume (1 / 2) 1 :=
    (continuous_const.sub (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hsin_bd : |(Real.sin (ω * 1 + φ) - Real.sin (ω * (1 / 2) + φ)) / ω| ≤ 1 / 4 := by
    rw [abs_div]
    have h2 : |Real.sin (ω * 1 + φ) - Real.sin (ω * (1 / 2) + φ)| ≤ 2 := by
      calc
        |Real.sin (ω * 1 + φ) - Real.sin (ω * (1 / 2) + φ)|
            ≤ |Real.sin (ω * 1 + φ)| + |Real.sin (ω * (1 / 2) + φ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    calc
      |Real.sin (ω * 1 + φ) - Real.sin (ω * (1 / 2) + φ)| / |ω|
          ≤ 2 / |ω| := div_le_div_of_nonneg_right h2 (abs_nonneg ω)
      _ ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hω
      _ = 1 / 4 := by norm_num
  have hbd := (abs_le.mp hsin_bd).2
  linarith [show (1 - Real.sin (ω * 1 + φ) / ω) - (1 / 2 - Real.sin (ω * (1 / 2) + φ) / ω) =
    1 / 2 - (Real.sin (ω * 1 + φ) - Real.sin (ω * (1 / 2) + φ)) / ω by ring]

private theorem regime2_oscillation_gap
    {β₀ MZ : ℝ} (hβ₀ : 1 ≤ β₀) (hMZ : 0 < MZ)
    (hZ : ∀ {β : ℝ}, β₀ ≤ β → β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧ ∀ (p q : ℕ) {β : ℝ}, β₀ ≤ β →
      32 * Real.sqrt β < (p + q : ℝ) → su3CharRatio p q β ≤ 1 - c₂ := by
  let K : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / MZ
  let c₀ : ℝ := K / (64 * 256)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨min c₀ (1 / 2), lt_min hc₀_pos (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun p q {β} hβ hgt => ?_⟩
  have hβ1 : 1 ≤ β := hβ₀.trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hpq1 : 1 ≤ p + q := by
    by_contra h
    have h0 : p + q = 0 := by omega
    have h0r : (p : ℝ) + (q : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hbox := one_sub_su3CharRatio_box_lb hβ1 (hZ hβ) hMZ
    (a := 0) (b := 1 / 4) (c := 1 / 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) p q
  have hsex_lb : ∀ u₁ ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ u₂ ∈ Set.Icc (1 / 2 : ℝ) 1,
      (1 / 64 : ℝ) * (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
        (irrepDim p q : ℝ)) ≤
      su3Sextic u₁ u₂ *
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂
    have hsex : (1 / 64 : ℝ) ≤ su3Sextic u₁ u₂ := by
      unfold su3Sextic
      have ha : (1 / 4 : ℝ) ≤ u₂ - u₁ := by linarith [hu₁.2, hu₂.1]
      have hb : (1 : ℝ) ≤ 2 * u₂ + u₁ := by linarith [hu₁.1, hu₂.1]
      have hc : (1 / 2 : ℝ) ≤ 2 * u₁ + u₂ := by linarith [hu₁.1, hu₂.1]
      have ha2 : (1 / 16 : ℝ) ≤ (u₁ - u₂) ^ 2 := by
        rw [show (u₁ - u₂) ^ 2 = (u₂ - u₁) ^ 2 by ring]
        nlinarith
      have hb2 : (1 : ℝ) ≤ (2 * u₂ + u₁) ^ 2 := by nlinarith
      have hc2 : (1 / 4 : ℝ) ≤ (2 * u₁ + u₂) ^ 2 := by nlinarith
      have hm12 := mul_le_mul ha2 hb2 (by positivity) (by positivity)
      have hm123 := mul_le_mul hm12 hc2 (by positivity) (by positivity)
      linarith
    have hre :
        (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re ≤ (irrepDim p q : ℝ) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_su3Char_le p q _ _))
    have h1r : 0 ≤ 1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
        (irrepDim p q : ℝ) := by
      have : (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ) ≤ 1 :=
        (div_le_one hd_pos).mpr hre
      linarith
    exact mul_le_mul_of_nonneg_right hsex h1r
  let Fterm : (ℕ × ℕ × ℕ) → ℝ → ℝ → ℝ := fun w u₁ u₂ =>
    1 - Real.cos (gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))
  have hF_u : ∀ w : ℕ × ℕ × ℕ, Continuous (fun r : ℝ × ℝ => Fterm w r.1 r.2) := by
    intro w
    dsimp [Fterm, gtPhase]
    fun_prop
  have hint_expand :
      (∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ),
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re / (irrepDim p q : ℝ))) =
      (irrepDim p q : ℝ)⁻¹ * ∑ w ∈ gtFinset p q,
        ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := by
    have hrew :
        (fun u₁ : ℝ => ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ),
          (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ))) =
        fun u₁ : ℝ => (irrepDim p q : ℝ)⁻¹ * ∑ w ∈ gtFinset p q,
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := by
      ext u₁
      have hin : (fun u₂ : ℝ => 1 - (su3Char p q (u₁ / Real.sqrt β)
          (u₂ / Real.sqrt β)).re / (irrepDim p q : ℝ)) =
          fun u₂ : ℝ =>
            (irrepDim p q : ℝ)⁻¹ * ∑ w ∈ gtFinset p q, Fterm w u₁ u₂ := by
        ext u₂
        have hfrac : 1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ) =
            (irrepDim p q : ℝ)⁻¹ * ((irrepDim p q : ℝ) -
              (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re) := by
          field_simp [hd_pos.ne']
        rw [hfrac, irrepDim_sub_su3Char_re_eq_gt_sum]
      rw [hin, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      intro w _
      exact ((hF_u w).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (1 / 2) 1
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    intro w _
    have hc_w : Continuous
        (fun u₁ : ℝ => ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hF_u w) (1 / 2) 1
    exact hc_w.intervalIntegrable 0 (1 / 4)
  have hgood_lb : ∀ w ∈ gtGood p q,
      (1 / 16 : ℝ) ≤
        ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := by
    intro w hw
    have hw_mu : ((p + q : ℕ) : ℝ) / 4 ≤ |gtMu2 p q w| := (Finset.mem_filter.mp hw).2
    have hω : 8 ≤ |gtMu2 p q w / Real.sqrt β| := by
      rw [abs_div, abs_of_pos hrt_pos]
      have h1 : 8 * Real.sqrt β ≤ |gtMu2 p q w| := by
        have hgt' : 32 * Real.sqrt β < ((p + q : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
      exact (le_div_iff₀ hrt_pos).mpr h1
    have hinner : ∀ u₁ : ℝ, (1 / 4 : ℝ) ≤
        ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := fun u₁ => by
      have hfn : (fun u₂ : ℝ => Fterm w u₁ u₂) = fun u₂ =>
          1 - Real.cos ((gtMu2 p q w / Real.sqrt β) * u₂ +
            gtMu1 p q w * (u₁ / Real.sqrt β)) := by
        ext u₂
        dsimp [Fterm, gtPhase]
        congr 2; ring
      rw [hfn]
      exact osc_interval_lb hω
    have hc_u₁ : Continuous
        (fun u₁ : ℝ => ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hF_u w) (1 / 2) 1
    calc
      (1 / 16 : ℝ) = ∫ _u₁ in (0 : ℝ)..(1 / 4 : ℝ), (1 / 4 : ℝ) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      _ ≤ ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
            ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ :=
        intervalIntegral.integral_mono_on (by norm_num)
          (continuous_const.intervalIntegrable 0 (1 / 4))
          (hc_u₁.intervalIntegrable 0 (1 / 4)) fun u₁ _ => hinner u₁
  have hsum_lb : ((gtGood p q).card : ℝ) * (1 / 16 : ℝ) ≤
      ∑ w ∈ gtFinset p q,
        ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := by
    have hsub : ∑ w ∈ gtGood p q,
        ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ ≤
        ∑ w ∈ gtFinset p q,
        ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => ?_
      refine intervalIntegral.integral_nonneg (by norm_num) fun u₁ _ => ?_
      refine intervalIntegral.integral_nonneg (by norm_num) fun u₂ _ => ?_
      dsimp [Fterm]
      linarith [Real.cos_le_one (gtPhase p q w (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))]
    calc
      ((gtGood p q).card : ℝ) * (1 / 16 : ℝ) = ∑ _w ∈ gtGood p q, (1 / 16 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ gtGood p q,
          ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
            ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), Fterm w u₁ u₂ :=
        Finset.sum_le_sum fun w hw => hgood_lb w hw
      _ ≤ _ := hsub
  have hint_plain : (1 / 256 : ℝ) ≤
      ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ),
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ)) := by
    rw [hint_expand]
    have hcard := gtGood_card_ge p q hpq1
    have hm2 : (irrepDim p q : ℝ) / 256 ≤
        ((gtGood p q).card : ℝ) * (1 / 16 : ℝ) := by linarith
    have hm3 := mul_le_mul_of_nonneg_left (hm2.trans hsum_lb) (inv_nonneg.mpr hd_pos.le)
    rwa [show (irrepDim p q : ℝ)⁻¹ * ((irrepDim p q : ℝ) / 256) = 1 / 256 by
      field_simp [hd_pos.ne']] at hm3
  have hsc : Continuous (fun r : ℝ × ℝ => (r.1 / Real.sqrt β, r.2 / Real.sqrt β)) :=
    (continuous_fst.div_const (Real.sqrt β)).prodMk (continuous_snd.div_const (Real.sqrt β))
  have hc_sub : Continuous (fun r : ℝ × ℝ =>
      1 - (su3Char p q (r.1 / Real.sqrt β) (r.2 / Real.sqrt β)).re / (irrepDim p q : ℝ)) :=
    continuous_const.sub
      ((Complex.continuous_re.comp ((continuous_su3Char p q).comp hsc)).div_const _)
  have hc_sub_mul : Continuous (fun r : ℝ × ℝ => (1 / 64 : ℝ) *
      (1 - (su3Char p q (r.1 / Real.sqrt β) (r.2 / Real.sqrt β)).re / (irrepDim p q : ℝ))) :=
    continuous_const.mul hc_sub
  have hh_u : Continuous (fun r : ℝ × ℝ => su3Sextic r.1 r.2 *
      (1 - (su3Char p q (r.1 / Real.sqrt β) (r.2 / Real.sqrt β)).re / (irrepDim p q : ℝ))) :=
    continuous_su3Sextic.mul hc_sub
  have hint_sex : (1 / 64 : ℝ) *
      ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ),
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ)) ≤
      ∫ u₁ in (0 : ℝ)..(1 / 4 : ℝ),
        ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), su3Sextic u₁ u₂ *
          (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ)) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    have hc1 : Continuous (fun u₁ : ℝ => ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), (1 / 64 : ℝ) *
        (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_sub_mul (1 / 2) 1
    have hc2 : Continuous (fun u₁ : ℝ =>
        ∫ u₂ in (1 / 2 : ℝ)..(1 : ℝ), su3Sextic u₁ u₂ *
          (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh_u (1 / 2) 1
    refine intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable 0 (1 / 4))
      (hc2.intervalIntegrable 0 (1 / 4)) fun u₁ hu₁ => ?_
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((hc_sub_mul.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (1 / 2) 1)
      ((hh_u.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (1 / 2) 1)
      fun u₂ hu₂ => hsex_lb u₁ hu₁ u₂ hu₂
  have hfin : c₀ ≤ 1 - su3CharRatio p q β := by
    have hm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hint_plain (by norm_num : (0 : ℝ) ≤ 1 / 64)).trans hint_sex)
      (by positivity : 0 ≤ K)
    have hKrew : (6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / MZ = K := rfl
    have hc0rew : K * (1 / 64 * (1 / 256)) = c₀ := by dsimp [c₀]; ring
    rw [hKrew] at hbox
    rw [hc0rew] at hm
    exact hm.trans hbox
  linarith [min_le_left c₀ (1 / 2 : ℝ)]

private theorem parseval_ratio_bound
    {β₀ mZ MZ : ℝ} (hmZ : 0 < mZ)
    (hZ : ∀ {β : ℝ}, β₀ ≤ β → mZ ≤ β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ∧
      β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ (p q : ℕ) {β : ℝ}, 0 < β → β₀ ≤ β →
      su3CharRatio p q β ^ 2 ≤ CP * β ^ 4 / (irrepDim p q : ℝ) ^ 2 := by
  let CP : ℝ := MZ / (16 * mZ ^ 2)
  have hCP_pos : 0 < CP := by
    have : 0 < MZ := by
      have := hZ (le_refl β₀)
      linarith
    positivity
  refine ⟨CP, hCP_pos, fun p q {β} hβ_pos hβ => ?_⟩
  have h2β : β₀ ≤ 2 * β := by linarith
  have hZ1 := (hZ hβ).1
  have hZ2 := (hZ h2β).2
  have hbes := su3_bessel_inequality {(p, q)} β
  rw [Finset.sum_singleton] at hbes
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hZ2_le : su3PlaqZ (2 * β) ≤ MZ * Real.exp (2 * β) / ((2 * β) ^ 4) := by
    have h2 : (2 * β) ^ 4 * Real.exp (-(2 * β)) * su3PlaqZ (2 * β) ≤ MZ := by linarith
    have hexp_pos : 0 < Real.exp (-(2 * β)) := Real.exp_pos _
    have hexp2 : (Real.exp (-(2 * β)))⁻¹ = Real.exp (2 * β) := by
      rw [Real.exp_neg, inv_inv]
    rw [le_div_iff₀ (by positivity)]
    calc
      su3PlaqZ (2 * β) * (2 * β) ^ 4
          = (2 * β) ^ 4 * su3PlaqZ (2 * β) := by ring
      _ ≤ MZ / Real.exp (-(2 * β)) := (le_div_iff₀' hexp_pos).mpr (by linarith)
      _ = MZ * Real.exp (2 * β) := by rw [div_eq_mul_inv, hexp2]
  have hmZ_sq : mZ ^ 2 * Real.exp (2 * β) / β ^ 8 ≤ su3PlaqZ β ^ 2 := by
    have h1 : mZ * Real.exp β / β ^ 4 ≤ su3PlaqZ β := by
      have hexp_pos : 0 < Real.exp (-β) := Real.exp_pos _
      rw [div_le_iff₀ (by positivity)]
      calc
        mZ * Real.exp β = mZ / Real.exp (-β) := by rw [Real.exp_neg, div_inv_eq_mul]
        _ ≤ β ^ 4 * su3PlaqZ β := (div_le_iff₀' hexp_pos).mpr (by linarith)
        _ = su3PlaqZ β * β ^ 4 := by ring
    have hsq := mul_le_mul h1 h1 (by positivity) (by positivity)
    rw [div_mul_div_comm] at hsq
    have hlhs : mZ * Real.exp β * (mZ * Real.exp β) / (β ^ 4 * β ^ 4) =
        mZ ^ 2 * Real.exp (2 * β) / β ^ 8 := by
      have he : Real.exp β * Real.exp β = Real.exp (2 * β) := by
        rw [← Real.exp_add, two_mul]
      calc
        mZ * Real.exp β * (mZ * Real.exp β) / (β ^ 4 * β ^ 4)
            = mZ ^ 2 * (Real.exp β * Real.exp β) / β ^ 8 := by ring
        _ = mZ ^ 2 * Real.exp (2 * β) / β ^ 8 := by rw [he]
    rw [hlhs, ← sq] at hsq
    exact hsq
  have hdiv : su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 ≤ CP * β ^ 4 := by
    rw [div_le_iff₀ (pow_pos hz_pos 2)]
    have hexp2_pos : 0 < Real.exp (2 * β) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hmZ_sq (by positivity : 0 ≤ CP * β ^ 4)
    have hsimp : CP * β ^ 4 * (mZ ^ 2 * Real.exp (2 * β) / β ^ 8) =
        MZ * Real.exp (2 * β) / (2 * β) ^ 4 := by
      dsimp [CP]
      field_simp [hmZ.ne', hβ_pos.ne']
      ring
    linarith
  have hratio_sq : su3CharRatio p q β ^ 2 =
      (su3CharCoeff p q β ^ 2 / su3PlaqZ β ^ 2) / (irrepDim p q : ℝ) ^ 2 := by
    unfold su3CharRatio
    field_simp [hz_pos.ne', hd_pos.ne']
  rw [hratio_sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcc : su3CharCoeff p q β ^ 2 / su3PlaqZ β ^ 2 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 :=
    div_le_div_of_nonneg_right hbes (by positivity)
  exact hcc.trans hdiv

private theorem pow_mul_one_sub_tendsto_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto (fun A : ℕ => (1 - c) ^ A * ((A : ℝ) + 2) ^ 4) Filter.atTop (nhds 0) := by
  let r : ℝ := -Real.log (1 - c)
  have hr_pos : 0 < r := by
    dsimp [r]
    rw [neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  have hsc : Filter.Tendsto (fun A : ℕ => r * (A : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hr_pos tendsto_natCast_atTop_atTop
  have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hsc
  have hc' := hc.const_mul (r ^ 4)⁻¹
  rw [mul_zero] at hc'
  have hshift : Filter.Tendsto (fun A : ℕ => (1 - c) ^ A * (A : ℝ) ^ 4)
      Filter.atTop (nhds 0) := by
    refine hc'.congr fun A => ?_
    have h1c : (1 - c) ^ A = Real.exp (-(r * (A : ℝ))) := by
      rw [← Real.rpow_natCast (1 - c) A, Real.rpow_def_of_pos (by linarith)]
      congr 1
      dsimp [r]; ring
    dsimp only [Function.comp_def]
    rw [h1c, mul_pow]
    field_simp [hr_pos.ne']
  have hcomb := (hshift.comp (Filter.tendsto_add_atTop_nat 2)).const_mul ((1 - c) ^ (-2 : ℤ))
  rw [mul_zero] at hcomb
  refine hcomb.congr fun A => ?_
  dsimp only [Function.comp_def]
  rw [zpow_neg, show A + 2 = 2 + A by omega, pow_add, Nat.cast_add, Nat.cast_ofNat]
  have hne : (1 - c) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  field_simp [hne]
  ring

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
      _ ≤ ∑' i : ↑((s₀ : Set ι)ᶜ), ‖F n i.1 - g i.1‖ :=
            norm_tsum_le_tsum_norm hd_sub.norm
      _ ≤ ∑' i : ↑((s₀ : Set ι)ᶜ), 2 * b i.1 := by
            refine hd_sub.norm.tsum_le_tsum (fun i => ?_) (hb_sub.mul_left 2)
            calc ‖F n i.1 - g i.1‖
                ≤ ‖F n i.1‖ + ‖g i.1‖ := norm_sub_le _ _
              _ ≤ b i.1 + b i.1 := add_le_add (hbd n i.1) (hg_bd i.1)
              _ = 2 * b i.1 := by ring
      _ = 2 * ∑' i : ↑((s₀ : Set ι)ᶜ), b i.1 := tsum_mul_left
  have hfin_lt : ∑ i ∈ s₀, |F n i - g i| < ε / 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hd
    exact hd
  have htri : |∑ i ∈ s₀, (F n i - g i) +
      ∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)| ≤
      (∑ i ∈ s₀, |F n i - g i|) + |∑' i : ↑((s₀ : Set ι)ᶜ), (F n i.1 - g i.1)| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  linarith

/-- **Migdal-Witten 2D Yang-Mills continuum limit on the flat torus `T²`**:
for any physical dimensionless area `τ > 0` (`β = A / τ`),
`lim_{A → ∞} su3TorusRatio A (A / τ) = ∑' (p, q), exp (-3 * C₂(p, q) * τ)`. -/
theorem tendsto_su3TorusRatio_continuum_ym2 {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun A : ℕ => su3TorusRatio A ((A : ℝ) / τ)) Filter.atTop
      (nhds (∑' r : ℕ × ℕ, Real.exp (-3 * irrepCasimir r.1 r.2 * τ))) := by
  rcases plaqz_rescaled_bounds with ⟨β₀, mZ, MZ, hβ₀, hmZ, hMZ, hZ⟩
  rcases regime1_exponential_bound hβ₀ hMZ (fun hβ => (hZ hβ).2) with ⟨c₁, hc₁, hR1⟩
  rcases regime2_oscillation_gap hβ₀ hMZ (fun hβ => (hZ hβ).2) with
    ⟨c₂, hc₂_pos, hc₂_lt, hR2⟩
  rcases parseval_ratio_bound hmZ hZ with ⟨CP, hCP, hParseval⟩
  have hq_lim := pow_mul_one_sub_tendsto_zero hc₂_pos hc₂_lt
  have hB2_ex : ∃ B₂ : ℝ, 0 < B₂ ∧
      ∀ A : ℕ, (1 - c₂) ^ A * ((A : ℝ) + 2) ^ 4 ≤ B₂ := by
    have hbd := hq_lim.bddAbove_range
    rcases hbd with ⟨B, hB⟩
    refine ⟨max B 1, by positivity, fun A => ?_⟩
    exact (hB ⟨A, rfl⟩).trans (le_max_left _ _)
  rcases hB2_ex with ⟨B₂, hB₂_pos, hB₂⟩
  let N₀ : ℕ := max 2 (Nat.ceil (β₀ * τ) + 1)
  let bound : ℕ × ℕ → ℝ := fun r =>
    Real.exp (-c₁ * τ * irrepCasimir r.1 r.2) +
      (B₂ * CP / τ ^ 4) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹
  have hb_sum : Summable bound := by
    have h1 : Summable (fun r : ℕ × ℕ => Real.exp (-c₁ * τ * irrepCasimir r.1 r.2)) :=
      (summable_ym2_torus_term (mul_pos hc₁ hτ)).congr fun r => by
        congr 1; ring
    exact h1.add (summable_inv_irrepDim_sq.mul_left _)
  rw [← Filter.tendsto_add_atTop_iff_nat N₀]
  let F : ℕ → ℕ × ℕ → ℝ := fun k r =>
    su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ) ^ (k + N₀)
  have hF_lim : ∀ r : ℕ × ℕ, Filter.Tendsto (fun k : ℕ => F k r) Filter.atTop
      (nhds (Real.exp (-3 * irrepCasimir r.1 r.2 * τ))) := by
    intro r
    have hβ_top :
        Filter.Tendsto (fun k : ℕ => ((k + N₀ : ℕ) : ℝ) / τ) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat N₀)).atTop_div_const hτ
    have hsig := (tendsto_beta_mul_su3StringTension r.1 r.2).comp hβ_top
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hsig.const_mul (-τ))
    have hlim_eq : Real.exp (-τ * (3 * irrepCasimir r.1 r.2)) =
        Real.exp (-3 * irrepCasimir r.1 r.2 * τ) := by congr 1; ring
    rw [hlim_eq] at hexp
    refine hexp.congr fun k => ?_
    dsimp [F]
    have hβ_pos : 0 < ((k + N₀ : ℕ) : ℝ) / τ := by
      have hk_pos : (0 : ℝ) < ((k + N₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < k + N₀)
      exact div_pos hk_pos hτ
    have hu_pos : 0 < su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ) :=
      su3CharRatio_pos hβ_pos
    unfold su3StringTension
    have harg : -τ * ((((k + N₀ : ℕ) : ℝ) / τ) *
        -Real.log (su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ))) =
        ((k + N₀ : ℕ) : ℝ) *
          Real.log (su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ)) := by
      field_simp [hτ.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log hu_pos]
  have hF_bd : ∀ k : ℕ, ∀ r : ℕ × ℕ, ‖F k r‖ ≤ bound r := by
    intro k r
    let A : ℕ := k + N₀
    let β : ℝ := (A : ℝ) / τ
    have hA2 : 2 ≤ A := le_trans (le_max_left _ _) (Nat.le_add_left N₀ k)
    have hβ_ge : β₀ ≤ β := by
      have hceil : β₀ * τ ≤ ((Nat.ceil (β₀ * τ) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (β₀ * τ)
        push_cast; linarith
      have hN : ((Nat.ceil (β₀ * τ) + 1 : ℕ) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (Nat.le_add_left N₀ k)
      exact (le_div_iff₀ hτ).mpr (hceil.trans hN)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by linarith) hβ_ge
    have hu_pos : 0 < su3CharRatio r.1 r.2 β := su3CharRatio_pos hβ_pos
    dsimp [F, bound]
    rw [abs_of_nonneg (pow_nonneg hu_pos.le _)]
    by_cases hreg : (r.1 + r.2 : ℝ) ≤ 32 * Real.sqrt β
    · have hu_exp := hR1 r.1 r.2 hβ_ge hreg
      have hpow : su3CharRatio r.1 r.2 β ^ A ≤
          Real.exp (-c₁ * irrepCasimir r.1 r.2 / β) ^ A :=
        pow_le_pow_left₀ hu_pos.le hu_exp A
      have hexp_eq : Real.exp (-c₁ * irrepCasimir r.1 r.2 / β) ^ A =
          Real.exp (-c₁ * τ * irrepCasimir r.1 r.2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [β]
        have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
        field_simp [hτ.ne', hA_ne]
      rw [hexp_eq] at hpow
      exact le_add_of_le_of_nonneg hpow (by positivity)
    · have hgt : 32 * Real.sqrt β < (r.1 + r.2 : ℝ) := not_le.mp hreg
      have hu_gap := hR2 r.1 r.2 hβ_ge hgt
      have hpar := hParseval r.1 r.2 hβ_pos hβ_ge
      have hsp : A = (A - 2) + 2 := by omega
      have hpowA : su3CharRatio r.1 r.2 β ^ A =
          su3CharRatio r.1 r.2 β ^ (A - 2) * su3CharRatio r.1 r.2 β ^ 2 := by
        conv_lhs => rw [hsp, pow_add]
      have h1 : su3CharRatio r.1 r.2 β ^ (A - 2) ≤ (1 - c₂) ^ (A - 2) :=
        pow_le_pow_left₀ hu_pos.le hu_gap (A - 2)
      have hmul : su3CharRatio r.1 r.2 β ^ A ≤
          (1 - c₂) ^ (A - 2) * (CP * β ^ 4 / (irrepDim r.1 r.2 : ℝ) ^ 2) := by
        rw [hpowA]
        exact mul_le_mul h1 hpar (by positivity) (by positivity)
      have hB2_le : (1 - c₂) ^ (A - 2) * (A : ℝ) ^ 4 ≤ B₂ := by
        have h1' := hB₂ (A - 2)
        have hcast : ((A - 2 : ℕ) : ℝ) + 2 = (A : ℝ) := by
          have : (A - 2 : ℕ) + 2 = A := by omega
          exact_mod_cast this
        rwa [hcast] at h1'
      have htail : (1 - c₂) ^ (A - 2) * (CP * β ^ 4 / (irrepDim r.1 r.2 : ℝ) ^ 2) ≤
          (B₂ * CP / τ ^ 4) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹ := by
        have heq : (1 - c₂) ^ (A - 2) * (CP * β ^ 4 / (irrepDim r.1 r.2 : ℝ) ^ 2) =
            ((1 - c₂) ^ (A - 2) * (A : ℝ) ^ 4) *
              (CP / τ ^ 4 * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹) := by
          dsimp [β]; rw [div_pow]; ring
        rw [heq, show (B₂ * CP / τ ^ 4) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹ =
          B₂ * (CP / τ ^ 4 * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹) by ring]
        exact mul_le_mul_of_nonneg_right hB2_le (by positivity)
      exact le_add_of_nonneg_of_le (Real.exp_pos _).le (hmul.trans htail)
  have hlim := tsum_tendsto_of_dominated hb_sum hF_lim hF_bd
  unfold su3TorusRatio
  exact hlim

/-! ### Part E: General `(p, q)` Strong-Coupling Asymptotics & Degree Scaling -/

theorem pieriCoeff_eq_choose :
    ∀ (n p q : ℕ), p + q = n → pieriCoeff n p q = Nat.choose n p := by
  intro n
  induction n with
  | zero =>
      intro p q hpq
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0 hq0
      simp [pieriCoeff]
  | succ m ih =>
      intro p q hpq
      unfold pieriCoeff pieriFundNext pieriAntiNext
      have h2 : (if 0 < q then pieriCoeff m (p + 1) (q - 1) else 0) = 0 := by
        split_ifs with hq
        · exact pieriCoeff_support m (p + 1) (q - 1) (by omega)
        · rfl
      have h3 : pieriCoeff m p (q + 1) = 0 := pieriCoeff_support m p (q + 1) (by omega)
      have h5 : (if 0 < p then pieriCoeff m (p - 1) (q + 1) else 0) = 0 := by
        split_ifs with hp
        · exact pieriCoeff_support m (p - 1) (q + 1) (by omega)
        · rfl
      have h6 : pieriCoeff m (p + 1) q = 0 := pieriCoeff_support m (p + 1) q (by omega)
      rw [h2, h3, h5, h6]
      rcases p with _ | p
      · have hq : q = m + 1 := by omega
        subst hq
        simp [ih 0 m (by omega)]
      · rcases q with _ | q
        · have hpm : p = m := by omega
          subst hpm
          simp [ih p 0 rfl]
        · have h1 : pieriCoeff m p (q + 1) = Nat.choose m p := ih p (q + 1) (by omega)
          have h4 : pieriCoeff m (p + 1) q = Nat.choose m (p + 1) := ih (p + 1) q (by omega)
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, add_zero]
          rw [h1, h4, Nat.choose_succ_succ]

theorem pieriCoeff_le_six_pow : ∀ (n p q : ℕ), pieriCoeff n p q ≤ 6 ^ n := by
  intro n
  induction n with
  | zero =>
      intro p q
      unfold pieriCoeff
      split_ifs <;> norm_num
  | succ n ih =>
      intro p q
      unfold pieriCoeff pieriFundNext pieriAntiNext
      have h1 : (if 0 < p then pieriCoeff n (p - 1) q else 0) ≤ 6 ^ n := by
        split_ifs <;> [exact ih _ _; exact Nat.zero_le _]
      have h2 : (if 0 < q then pieriCoeff n (p + 1) (q - 1) else 0) ≤ 6 ^ n := by
        split_ifs <;> [exact ih _ _; exact Nat.zero_le _]
      have h3 : pieriCoeff n p (q + 1) ≤ 6 ^ n := ih _ _
      have h4 : (if 0 < q then pieriCoeff n p (q - 1) else 0) ≤ 6 ^ n := by
        split_ifs <;> [exact ih _ _; exact Nat.zero_le _]
      have h5 : (if 0 < p then pieriCoeff n (p - 1) (q + 1) else 0) ≤ 6 ^ n := by
        split_ifs <;> [exact ih _ _; exact Nat.zero_le _]
      have h6 : pieriCoeff n (p + 1) q ≤ 6 ^ n := ih _ _
      calc
        _ ≤ 6 ^ n + 6 ^ n + 6 ^ n + (6 ^ n + 6 ^ n + 6 ^ n) := by omega
        _ = 6 ^ (n + 1) := by ring

theorem tendsto_su3CharCoeff_strong_general (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ => su3CharCoeff p q β / (β / 6) ^ (p + q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((p.factorial : ℝ) * (q.factorial : ℝ)))) := by
  let L : ℝ := 1 / ((p.factorial : ℝ) * (q.factorial : ℝ))
  let C : ℝ := (6 : ℝ) ^ (p + q + 1) * Real.exp 1
  have hzero : Filter.Tendsto (fun β : ℝ => C * β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Filter.Tendsto (fun β : ℝ => C * β) (nhds (0 : ℝ)) (nhds (C * 0)) :=
      tendsto_const_nhds.mul continuous_id.continuousAt
    rw [mul_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio 1, Iio_mem_nhds (by norm_num), fun β ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  refine Filter.eventually_of_mem hmem fun β ⟨hβ0, hβ1⟩ => ?_
  have hterm_eq : ∀ n : ℕ,
      ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n) =
        (β / 6) ^ n * ((pieriCoeff n p q : ℝ) / (n.factorial : ℝ)) := fun n => by
    have h6 : (6 : ℝ) ^ n = (3 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [div_pow, div_pow]
    field_simp [h6]
    rw [h6]
    ring
  have hsum_pq : ∀ β' : ℝ,
      Summable (fun n : ℕ =>
        (β' / 6) ^ n * ((pieriCoeff n p q : ℝ) / (n.factorial : ℝ))) := by
    intro β'
    have hre : Summable (fun n : ℕ => ((|β'| : ℝ) ^ n / (n.factorial : ℝ))) := by
      simpa using (Real.summable_pow_div_factorial |β'|)
    refine Summable.of_norm_bounded hre fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (pieriCoeff n p q)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    have hp6 : (pieriCoeff n p q : ℝ) ≤ (6 : ℝ) ^ n :=
      by exact_mod_cast pieriCoeff_le_six_pow n p q
    calc
      (|β'| / 6) ^ n * ((pieriCoeff n p q : ℝ) / (n.factorial : ℝ))
          ≤ (|β'| / 6) ^ n * ((6 : ℝ) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp6 (by positivity))
              (by positivity)
      _ = |β'| ^ n / (n.factorial : ℝ) := by
            rw [div_pow]; field_simp
  have hsplit := (hsum_pq β).sum_add_tsum_nat_add (p + q + 1)
  have heq_series : su3CharCoeff p q β =
      (∑ i ∈ Finset.range (p + q + 1),
        (β / 6) ^ i * ((pieriCoeff i p q : ℝ) / (i.factorial : ℝ))) +
      ∑' k : ℕ, (β / 6) ^ (k + (p + q + 1)) *
        ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) := by
    rw [su3CharCoeff_eq_tsum_pieri]
    simp_rw [hterm_eq]
    exact hsplit.symm
  have hfin_sum : (∑ i ∈ Finset.range (p + q + 1),
      (β / 6) ^ i * ((pieriCoeff i p q : ℝ) / (i.factorial : ℝ))) =
      (β / 6) ^ (p + q) * L := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [zero_add, pieriCoeff_eq_choose (p + q) p q rfl]
      congr 1
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
      rw [Nat.add_sub_cancel_left] at hfac
      have hfac_r : (((p + q).choose p : ℝ) * (p.factorial : ℝ)) * (q.factorial : ℝ) =
          ((p + q).factorial : ℝ) := by exact_mod_cast hfac
      have hp_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
      have hq_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
      have hpq_pos : (0 : ℝ) < ((p + q).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (p + q)
      dsimp [L]
      field_simp [hp_pos.ne', hq_pos.ne', hpq_pos.ne']
      linarith
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [pieriCoeff_support i p q hi]
      simp
  have hpow_ne : (β / 6) ^ (p + q) ≠ 0 := by positivity
  have hdiff : su3CharCoeff p q β / (β / 6) ^ (p + q) - L =
      (β / 6) * ∑' k : ℕ, (β / 6) ^ k *
        ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) := by
    rw [heq_series, hfin_sum, add_div, mul_div_cancel_left₀ _ hpow_ne]
    have hpull : (∑' k : ℕ, (β / 6) ^ (k + (p + q + 1)) *
        ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))) =
        (β / 6) ^ (p + q) * ((β / 6) * ∑' k : ℕ, (β / 6) ^ k *
          ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_add, pow_succ]
      ring
    rw [hpull, mul_div_cancel_left₀ _ hpow_ne]
    ring
  have htail_dom : Summable (fun k : ℕ =>
      (6 : ℝ) ^ (p + q + 1) * ((1 : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial 1).mul_left _
  have htail_bd : ∀ k : ℕ, 0 ≤ (β / 6) ^ k *
      ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) ∧
      (β / 6) ^ k *
        ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) ≤
        (6 : ℝ) ^ (p + q + 1) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    refine ⟨by positivity, ?_⟩
    have hp6 : (pieriCoeff (k + (p + q + 1)) p q : ℝ) ≤ (6 : ℝ) ^ (k + (p + q + 1)) := by
      exact_mod_cast pieriCoeff_le_six_pow (k + (p + q + 1)) p q
    have hfac_le : (k.factorial : ℝ) ≤ ((k + (p + q + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + (p + q + 1))
    have hβ_pow : (β / 6) ^ k ≤ (1 / 6 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h1 : (β / 6) ^ k * (6 : ℝ) ^ (k + (p + q + 1)) ≤ (6 : ℝ) ^ (p + q + 1) := by
      calc
        (β / 6) ^ k * (6 : ℝ) ^ (k + (p + q + 1))
            ≤ (1 / 6 : ℝ) ^ k * ((6 : ℝ) ^ k * (6 : ℝ) ^ (p + q + 1)) := by
              rw [pow_add]
              exact mul_le_mul_of_nonneg_right hβ_pow (by positivity)
        _ = (6 : ℝ) ^ (p + q + 1) := by
              rw [← mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    calc
      (β / 6) ^ k *
          ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))
          ≤ (β / 6) ^ k * ((6 : ℝ) ^ (k + (p + q + 1)) / (k.factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hp6 (by positivity) hfac_le) (by positivity)
      _ = ((β / 6) ^ k * (6 : ℝ) ^ (k + (p + q + 1))) *
            ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
            simp only [one_pow]; ring
      _ ≤ (6 : ℝ) ^ (p + q + 1) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
  have htail_sum : Summable (fun k : ℕ => (β / 6) ^ k *
      ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))) :=
    Summable.of_nonneg_of_le (fun k => (htail_bd k).1) (fun k => (htail_bd k).2) htail_dom
  have htail_le : ∑' k : ℕ, (β / 6) ^ k *
      ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) ≤
      (6 : ℝ) ^ (p + q + 1) * Real.exp 1 := by
    calc
      ∑' k : ℕ, (β / 6) ^ k *
          ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))
          ≤ ∑' k : ℕ, (6 : ℝ) ^ (p + q + 1) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) :=
            htail_sum.tsum_le_tsum (fun k => (htail_bd k).2) htail_dom
      _ = (6 : ℝ) ^ (p + q + 1) * Real.exp 1 := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
            congr 1
            simpa [div_eq_mul_inv] using
              (congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) 1).symm
  have htail_nn : 0 ≤ ∑' k : ℕ, (β / 6) ^ k *
      ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ)) :=
    tsum_nonneg fun k => (htail_bd k).1
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (by linarith : 0 < β / 6),
    abs_of_nonneg htail_nn]
  calc
    (β / 6) * ∑' k : ℕ, (β / 6) ^ k *
        ((pieriCoeff (k + (p + q + 1)) p q : ℝ) / ((k + (p + q + 1)).factorial : ℝ))
        ≤ β * ((6 : ℝ) ^ (p + q + 1) * Real.exp 1) := by
          refine mul_le_mul (by linarith) htail_le htail_nn hβ0.le
    _ = C * β := by dsimp [C]; ring

theorem tendsto_su3CharRatio_strong_general (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ => su3CharRatio p q β / (β / 6) ^ (p + q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((irrepDim p q : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)))) := by
  have hz : Filter.Tendsto su3PlaqZ (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h00 := tendsto_su3CharCoeff_strong_general 0 0
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero, add_zero] at h00
    exact h00
  have hc := tendsto_su3CharCoeff_strong_general p q
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hden : Filter.Tendsto (fun β : ℝ => (irrepDim p q : ℝ) * su3PlaqZ β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (irrepDim p q : ℝ)) := by
    simpa using hz.const_mul (irrepDim p q : ℝ)
  have hdiv := hc.div hden hd_pos.ne'
  have hlim : (1 / ((p.factorial : ℝ) * (q.factorial : ℝ))) / (irrepDim p q : ℝ) =
      1 / ((irrepDim p q : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) := by
    ring
  rw [hlim] at hdiv
  refine hdiv.congr' (eventually_nhdsWithin_of_forall fun β hβ => ?_)
  dsimp only [Pi.div_apply]
  unfold su3CharRatio
  have hpow : (β / 6) ^ (p + q) ≠ 0 := pow_ne_zero _ (div_ne_zero hβ.ne' (by norm_num))
  have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  field_simp [hpow, hd_pos.ne', hz_ne]

theorem tendsto_su3StringTension_strong_div (p q : ℕ) :
    Filter.Tendsto (fun β : ℝ => su3StringTension p q β / su3StringTension 1 0 β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p + q : ℕ) : ℝ)) := by
  let L : ℕ → ℕ → ℝ := fun a b =>
    1 / ((irrepDim a b : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ))
  have hL_pos : ∀ a b : ℕ, 0 < L a b := fun a b => by
    dsimp [L]
    have hd : (0 : ℝ) < (irrepDim a b : ℝ) := by exact_mod_cast irrepDim_pos a b
    have ha : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have hb : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
    positivity
  have hlog_sub : ∀ a b : ℕ, Filter.Tendsto
      (fun β : ℝ => Real.log (su3CharRatio a b β / (β / 6) ^ (a + b)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (L a b))) := fun a b =>
    (Real.continuousAt_log (hL_pos a b).ne').tendsto.comp
      (tendsto_su3CharRatio_strong_general a b)
  have hneg_log : Filter.Tendsto (fun β : ℝ => -Real.log (β / 6))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hdiv6 : Filter.Tendsto (fun β : ℝ => β / 6)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Filter.Tendsto (fun β : ℝ => β / 6)
            (nhds (0 : ℝ)) (nhds ((0 : ℝ) / 6)) :=
          continuous_id.div_const (6 : ℝ) |>.continuousAt
        rw [zero_div] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun β hβ => div_pos hβ (by norm_num)
    exact Filter.tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hdiv6)
  have hnum_err : Filter.Tendsto
      (fun β : ℝ => Real.log (su3CharRatio p q β / (β / 6) ^ (p + q)) / (-Real.log (β / 6)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hlog_sub p q).div_atTop hneg_log
  have hden_err : Filter.Tendsto
      (fun β : ℝ => Real.log (su3CharRatio 1 0 β / (β / 6) ^ (1 + 0)) / (-Real.log (β / 6)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hlog_sub 1 0).div_atTop hneg_log
  have hnum : Filter.Tendsto
      (fun β : ℝ => ((p + q : ℕ) : ℝ) -
        Real.log (su3CharRatio p q β / (β / 6) ^ (p + q)) / (-Real.log (β / 6)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p + q : ℕ) : ℝ)) := by
    simpa using tendsto_const_nhds.sub hnum_err
  have hden : Filter.Tendsto
      (fun β : ℝ => (1 : ℝ) -
        Real.log (su3CharRatio 1 0 β / (β / 6) ^ (1 + 0)) / (-Real.log (β / 6)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hden_err
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 6 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio 6, Iio_mem_nhds (by norm_num), fun β ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  refine Filter.eventually_of_mem hmem fun β ⟨hβ0, hβ6⟩ => ?_
  let t : ℝ := -Real.log (β / 6)
  have hlog6_lt : Real.log (β / 6) < 0 := Real.log_neg (by positivity) (by linarith)
  have ht_ne : t ≠ 0 := by dsimp [t]; linarith
  have hlog_split : ∀ a b : ℕ,
      su3StringTension a b β = ((a + b : ℕ) : ℝ) * t -
        Real.log (su3CharRatio a b β / (β / 6) ^ (a + b)) := fun a b => by
    unfold su3StringTension
    have hu : su3CharRatio a b β ≠ 0 := (su3CharRatio_pos hβ0).ne'
    have hp : (β / 6) ^ (a + b) ≠ 0 := by positivity
    rw [Real.log_div hu hp, Real.log_pow]
    dsimp [t]
    ring
  have hnum_eq : ((p + q : ℕ) : ℝ) -
      Real.log (su3CharRatio p q β / (β / 6) ^ (p + q)) / t =
      su3StringTension p q β / t := by
    rw [hlog_split p q]
    field_simp [ht_ne]
  have hden_eq : (1 : ℝ) - Real.log (su3CharRatio 1 0 β / (β / 6) ^ (1 + 0)) / t =
      su3StringTension 1 0 β / t := by
    rw [hlog_split 1 0]
    simp only [Nat.cast_one, add_zero, one_mul]
    field_simp [ht_ne]
  dsimp only [Pi.div_apply]
  change (((p + q : ℕ) : ℝ) - Real.log (su3CharRatio p q β / (β / 6) ^ (p + q)) / t) /
      ((1 : ℝ) - Real.log (su3CharRatio 1 0 β / (β / 6) ^ (1 + 0)) / t) =
    su3StringTension p q β / su3StringTension 1 0 β
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ ht_ne]

/-! ### Part F: Finite-Torus Creutz Ratio Convergence -/

/-- Finite-torus planar Creutz ratio extracted from `su3TorusFundCorr L R T' β`. -/
noncomputable def su3TorusCreutzRatio (L R T' : ℕ) (β : ℝ) : ℝ :=
  -Real.log (su3TorusFundCorr L (R + 1) T' β / su3TorusFundCorr L R T' β)

/-- As `T' → ∞`, `su3TorusCreutzRatio L R T' β` converges to `L * σ_{1,0}(β)`. -/
theorem tendsto_su3TorusCreutzRatio {L R : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun T' : ℕ => su3TorusCreutzRatio L R T' β) Filter.atTop
      (nhds ((L : ℝ) * su3StringTension 1 0 β)) := by
  have hu_pos : 0 < su3CharRatio 1 0 β := su3CharRatio_pos hβ
  have hnum := tendsto_su3TorusFundCorr_cylinder (R := R + 1) hL hβ
  have hden := tendsto_su3TorusFundCorr_cylinder (R := R) hL hβ
  have hden_ne : su3CharRatio 1 0 β ^ (L * R) ≠ 0 := (pow_pos hu_pos _).ne'
  have hdiv := hnum.div hden hden_ne
  have hdiv_eq : su3CharRatio 1 0 β ^ (L * (R + 1)) / su3CharRatio 1 0 β ^ (L * R) =
      su3CharRatio 1 0 β ^ L := by
    rw [show L * (R + 1) = L * R + L by ring, pow_add]
    field_simp [hden_ne]
  rw [hdiv_eq] at hdiv
  have hlog := (Real.continuousAt_log (pow_pos hu_pos L).ne').neg.tendsto.comp hdiv
  change Filter.Tendsto
    (fun T' => -Real.log (su3TorusFundCorr L (R + 1) T' β / su3TorusFundCorr L R T' β))
    Filter.atTop (nhds (-Real.log (su3CharRatio 1 0 β ^ L))) at hlog
  have hlim_eq : -Real.log (su3CharRatio 1 0 β ^ L) = (L : ℝ) * su3StringTension 1 0 β := by
    unfold su3StringTension
    rw [Real.log_pow]
    ring
  rw [hlim_eq] at hlog
  unfold su3TorusCreutzRatio
  exact hlog

end

end BotgeAnalysisLean
