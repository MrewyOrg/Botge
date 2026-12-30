/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Scattering.WaveOperators
public import BotgeQuantum3Lean.Scattering.CookMethod
public import BotgeQuantum2Lean.Core.RAGE

/-!
# Enss phase-space escape and geometric asymptotic completeness

Formalizes free Schrödinger spatial escape from bounded balls, short-range decay along the free
flow, closedness of the range of the isometric wave operator `Ω_+`, Enss's geometric asymptotic
completeness criterion, and the Lecture 3 capstone `thm_enss_phase_space`
(`thm:q3-enss-phase-space`):

* `indicatorBallCLM n R`: sharp spatial cutoff `1_{closedBall 0 R}` on `L²(ℝⁿ)` with norm `≤ 1`.
* `freeSchrodinger_spatial_escape`: for `n ≥ 1`, `R > 0`, and every `ψ ∈ L²(ℝⁿ)`,
  `‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ → 0` as `t → ±∞`.
* `freeSchrodinger_shortRange_tendsto_zero`: for bounded measurable `V : ℝⁿ → ℝ` vanishing at
  infinity, `‖mulPotCLM V (freeSchrodinger n t ψ)‖ → 0` as `t → ±∞`.
* `enss_range_closed`: `Set.range (waveOpPosCLM U U₀ 1 hpos)` is closed in `H`.
* `enss_asymptotic_completeness`: Enss outgoing/incoming/remainder decomposition along `t_k`
  implies `ψ ∈ Set.range (waveOpPosCLM U U₀ 1 hpos)` via intertwining and closedness.
* `thm_enss_phase_space`: Lecture 3 capstone bundling free escape, short-range decay, Enss
  completeness, and RAGE compact-cutoff escape (`RAGE.rage_theorem`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal SchwartzMap
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

section FreeEscape

/-- Real indicator of the closed ball `closedBall 0 R` in `ℝⁿ`. -/
def indicatorBallFun (n : ℕ) (R : ℝ) (x : Rn n) : ℝ :=
  (Metric.closedBall (0 : Rn n) R).indicator (fun _ => (1 : ℝ)) x

lemma measurable_indicatorBallFun (n : ℕ) (R : ℝ) : Measurable (indicatorBallFun n R) :=
  measurable_const.indicator measurableSet_closedBall

lemma abs_indicatorBallFun_le (n : ℕ) (R : ℝ) (x : Rn n) : |indicatorBallFun n R x| ≤ 1 := by
  unfold indicatorBallFun
  by_cases hx : x ∈ Metric.closedBall (0 : Rn n) R
  · simp [hx]
  · simp [hx]

/-- Sharp spatial cutoff `1_{closedBall 0 R}` as a contraction `L²(ℝⁿ) →L[ℂ] L²(ℝⁿ)`. -/
def indicatorBallCLM (n : ℕ) (R : ℝ) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  mulPotCLM (indicatorBallFun n R) (measurable_indicatorBallFun n R).aestronglyMeasurable
    zero_le_one (Eventually.of_forall (abs_indicatorBallFun_le n R))

theorem indicatorBallCLM_coeFn (n : ℕ) (R : ℝ) (ψ : L2 (Rn n)) :
    (indicatorBallCLM n R ψ : Rn n → ℂ) =ᵐ[volume]
      fun x => ((indicatorBallFun n R x : ℝ) : ℂ) * ψ x :=
  mulPotCLM_coeFn (indicatorBallFun n R) (measurable_indicatorBallFun n R).aestronglyMeasurable
    zero_le_one (Eventually.of_forall (abs_indicatorBallFun_le n R)) ψ

theorem indicatorBallCLM_opNorm_le (n : ℕ) (R : ℝ) : ‖indicatorBallCLM n R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [one_mul]
  have hsq : ‖indicatorBallCLM n R ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
      ((Lp.memLp _).integrable_norm_pow (by norm_num)) ?_
    filter_upwards [indicatorBallCLM_coeFn n R ψ] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_indicatorBallFun_le n R x)
  nlinarith [norm_nonneg (indicatorBallCLM n R ψ), norm_nonneg ψ]

/-- **Free Schrödinger spatial escape (Schwartz states)**: sharp `(4π|t|)^{-n/2}` ball decay. -/
theorem freeSchrodinger_spatial_escape_schwartz {n : ℕ} (hn : 0 < n) (R : ℝ) (f : 𝓢(Rn n, ℂ)) :
    Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖)
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖)
      atBot (𝓝 0) := by
  set B : Set (Rn n) := Metric.closedBall (0 : Rn n) R
  set K : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ y : Rn n, ‖f y‖) *
    Real.sqrt (volume.real B)
  have hK_nn : 0 ≤ K := by
    positivity
  have hbd : ∀ t : ℝ, t ≠ 0 →
      ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ ≤
        K * |t| ^ (-(n : ℝ) / 2) := by
    intro t ht
    have hdisp := freeSchrodinger_disp_L1_Linf_schwartz n ht f
    have hsq : ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ ^ 2 ≤
        (K * |t| ^ (-(n : ℝ) / 2)) ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      have hdom : Integrable (B.indicator (fun _ =>
          ((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖) ^ 2)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      calc ∫ x : Rn n, ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume)) x‖ ^ 2
          ≤ ∫ x : Rn n, B.indicator (fun _ =>
              ((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖) ^ 2) x := by
            refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num)) hdom ?_
            filter_upwards [indicatorBallCLM_coeFn n R (freeSchrodinger n t (f.toLp 2 volume)),
              hdisp] with x hx hd
            rw [hx]; unfold indicatorBallFun
            by_cases hxb : x ∈ B
            · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb,
                Complex.ofReal_one, one_mul]
              exact pow_le_pow_left₀ (norm_nonneg _) hd 2
            · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb,
                Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
        _ = ((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖) ^ 2 *
              volume.real B := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
              mul_comm]
        _ = (K * |t| ^ (-(n : ℝ) / 2)) ^ 2 := by
            dsimp only [K]
            rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (abs_nonneg t)]
            have hsq_v : Real.sqrt (volume.real B) ^ 2 = volume.real B :=
              Real.sq_sqrt measureReal_nonneg
            calc ((4 * Real.pi) ^ (-(n : ℝ) / 2) * |t| ^ (-(n : ℝ) / 2) *
                    ∫ y : Rn n, ‖f y‖) ^ 2 * volume.real B
                = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ y : Rn n, ‖f y‖) *
                    |t| ^ (-(n : ℝ) / 2)) ^ 2 * Real.sqrt (volume.real B) ^ 2 := by
                  rw [hsq_v]; ring
              _ = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * (∫ y : Rn n, ‖f y‖) *
                    Real.sqrt (volume.real B) * |t| ^ (-(n : ℝ) / 2)) ^ 2 := by ring
    nlinarith [norm_nonneg (indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))),
      show 0 ≤ K * |t| ^ (-(n : ℝ) / 2) by positivity]
  have hexp_neg : -(n : ℝ) / 2 < 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have ht_pos : Tendsto (fun t : ℝ => K * |t| ^ (-(n : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (-(n : ℝ) / 2)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (by linarith : 0 < (n : ℝ) / 2)
      exact this.congr fun t => by congr 1; ring
    have h2 : Tendsto (fun t : ℝ => K * t ^ (-(n : ℝ) / 2)) atTop (𝓝 0) := by
      simpa using h1.const_mul K
    refine h2.congr' ?_
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [abs_of_pos ht]
  have ht_neg : Tendsto (fun t : ℝ => K * |t| ^ (-(n : ℝ) / 2)) atBot (𝓝 0) := by
    have := ht_pos.comp tendsto_neg_atBot_atTop
    exact this.congr fun t => by simp [abs_neg]
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht_pos,
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht_neg⟩
  · filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht
    exact hbd t ht.ne'
  · filter_upwards [Filter.Iio_mem_atBot (0 : ℝ)] with t ht
    exact hbd t ht.ne

/-- **Free Schrödinger spatial escape**: for `n ≥ 1`, any `R : ℝ`, and every `ψ ∈ L²(ℝⁿ)`,
`‖1_{closedBall 0 R} e^{-i t (-Δ)} ψ‖ → 0` as `t → ±∞`. -/
theorem freeSchrodinger_spatial_escape {n : ℕ} (hn : 0 < n) (R : ℝ) (ψ : L2 (Rn n)) :
    Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖) atBot (𝓝 0) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Rn n) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have htri : ∀ (f : 𝓢(Rn n, ℂ)) (t : ℝ),
      ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ ≤
        ‖ψ - f.toLp 2 volume‖ +
          ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := fun f t => by
    calc ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖
        = ‖indicatorBallCLM n R (freeSchrodinger n t (ψ - f.toLp 2 volume)) +
            indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := by
          rw [← map_add, ← map_add, sub_add_cancel]
      _ ≤ ‖indicatorBallCLM n R (freeSchrodinger n t (ψ - f.toLp 2 volume))‖ +
            ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := norm_add_le _ _
      _ ≤ ‖indicatorBallCLM n R‖ * ‖freeSchrodinger n t (ψ - f.toLp 2 volume)‖ +
            ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ψ - f.toLp 2 volume‖ +
            ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := by
          rw [(freeSchrodinger n t).norm_map]
          gcongr; exact indicatorBallCLM_opNorm_le n R
      _ = ‖ψ - f.toLp 2 volume‖ +
            ‖indicatorBallCLM n R (freeSchrodinger n t (f.toLp 2 volume))‖ := by rw [one_mul]
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hdense ψ (ε / 2) (half_pos hε)
    have hf_d : ‖ψ - f.toLp 2 volume‖ < ε / 2 := by rw [dist_eq_norm] at hf; exact hf
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (freeSchrodinger_spatial_escape_schwartz hn R f).1
      (ε / 2) (half_pos hε)
    refine ⟨T, fun t ht => ?_⟩
    have hft := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hft ⊢
    linarith [htri f t]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hdense ψ (ε / 2) (half_pos hε)
    have hf_d : ‖ψ - f.toLp 2 volume‖ < ε / 2 := by rw [dist_eq_norm] at hf; exact hf
    have hbot := (Metric.tendsto_nhds.mp (freeSchrodinger_spatial_escape_schwartz hn R f).2)
      (ε / 2) (half_pos hε)
    filter_upwards [hbot] with t hft
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hft ⊢
    linarith [htri f t]

/-- **Short-range potential decay along the free flow**: for any bounded measurable potential
`V : ℝⁿ → ℝ` vanishing at infinity (`Tendsto V (cocompact (Rn n)) (𝓝 0)`),
`‖V e^{-i t (-Δ)} ψ‖ → 0` as `t → ±∞`. -/
theorem freeSchrodinger_shortRange_tendsto_zero {n : ℕ} (hn : 0 < n)
    (V : Rn n → ℝ) (hV_meas : AEStronglyMeasurable V volume) {C : ℝ} (hC : 0 ≤ C)
    (hV_bd : ∀ x, |V x| ≤ C)
    (hV_zero : Tendsto V (cocompact (Rn n)) (𝓝 0)) (ψ : L2 (Rn n)) :
    Tendsto (fun t : ℝ =>
        ‖mulPotCLM V hV_meas hC (Eventually.of_forall hV_bd) (freeSchrodinger n t ψ)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ =>
        ‖mulPotCLM V hV_meas hC (Eventually.of_forall hV_bd) (freeSchrodinger n t ψ)‖)
      atBot (𝓝 0) := by
  have hC_nn : 0 ≤ C := hC
  let Vop := mulPotCLM V hV_meas hC (Eventually.of_forall hV_bd)
  have hsplit : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ t : ℝ,
      ‖Vop (freeSchrodinger n t ψ)‖ ≤
        C * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ + ε / 2 := by
    intro ε hε
    set δ : ℝ := ε / (2 * (‖ψ‖ + 1))
    have hδ : 0 < δ := by positivity
    have hmem : {x : Rn n | |V x| < δ} ∈ cocompact (Rn n) := by
      have := (Metric.tendsto_nhds.mp hV_zero) δ hδ
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
    obtain ⟨R, hR_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : Rn n)
    refine ⟨R, fun t => ?_⟩
    set u : L2 (Rn n) := freeSchrodinger n t ψ
    have hsq : ‖Vop u‖ ^ 2 ≤
        (C * ‖indicatorBallCLM n R u‖ + δ * ‖u‖) ^ 2 := by
      have hpw' : ∀ᵐ x : Rn n ∂volume,
          ‖Vop u x‖ ^ 2 ≤
            C ^ 2 * ‖indicatorBallCLM n R u x‖ ^ 2 + δ ^ 2 * ‖u x‖ ^ 2 := by
        filter_upwards [mulPotCLM_coeFn V hV_meas hC (Eventually.of_forall hV_bd) u,
          indicatorBallCLM_coeFn n R u] with x hVx hIx
        rw [show Vop u x = _ from hVx, hIx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        unfold indicatorBallFun
        by_cases hx : x ∈ Metric.closedBall (0 : Rn n) R
        · simp only [Set.indicator_of_mem hx, abs_one, one_mul]
          have h1 : (|V x| * ‖u x‖) ^ 2 ≤ (C * ‖u x‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (hV_bd x) (norm_nonneg _)) 2
          nlinarith [sq_nonneg (δ * ‖u x‖)]
        · have hnotK : x ∉ K := fun hK => hx (hR_sub hK)
          have hsmall : |V x| < δ := hK_sub hnotK
          simp only [Set.indicator_of_notMem hx, abs_zero, zero_mul, zero_pow two_ne_zero,
            mul_zero, zero_add]
          have h1 : (|V x| * ‖u x‖) ^ 2 ≤ (δ * ‖u x‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)) 2
          nlinarith
      rw [L2_norm_sq_eq_integral (Vop u)]
      calc ∫ x : Rn n, ‖Vop u x‖ ^ 2
          ≤ ∫ x : Rn n, (C ^ 2 * ‖indicatorBallCLM n R u x‖ ^ 2 + δ ^ 2 * ‖u x‖ ^ 2) :=
            integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
              ((((Lp.memLp _).integrable_norm_pow (by norm_num)).const_mul _).add
                (((Lp.memLp _).integrable_norm_pow (by norm_num)).const_mul _)) hpw'
        _ = C ^ 2 * (∫ x : Rn n, ‖indicatorBallCLM n R u x‖ ^ 2) +
              δ ^ 2 * (∫ x : Rn n, ‖u x‖ ^ 2) := by
            rw [integral_add
              (((Lp.memLp _).integrable_norm_pow (by norm_num)).const_mul _)
              (((Lp.memLp _).integrable_norm_pow (by norm_num)).const_mul _),
              integral_const_mul, integral_const_mul]
        _ = C ^ 2 * ‖indicatorBallCLM n R u‖ ^ 2 + δ ^ 2 * ‖u‖ ^ 2 := by
            rw [← L2_norm_sq_eq_integral (indicatorBallCLM n R u), ← L2_norm_sq_eq_integral u]
        _ ≤ (C * ‖indicatorBallCLM n R u‖ + δ * ‖u‖) ^ 2 := by
            have ha : 0 ≤ C * ‖indicatorBallCLM n R u‖ := by positivity
            have hb : 0 ≤ δ * ‖u‖ := by positivity
            nlinarith
    have h1 : ‖Vop u‖ ≤ C * ‖indicatorBallCLM n R u‖ + δ * ‖u‖ := by
      have hnn : 0 ≤ C * ‖indicatorBallCLM n R u‖ + δ * ‖u‖ := by positivity
      nlinarith [norm_nonneg (Vop u), hnn]
    have hδu : δ * ‖u‖ ≤ ε / 2 := by
      rw [(freeSchrodinger n t).norm_map]
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg ψ]
    linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hsplit ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (freeSchrodinger_spatial_escape hn R ψ).1
      (ε / (2 * (C + 1))) (by positivity)
    refine ⟨T, fun t ht => ?_⟩
    have hft := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hft ⊢
    have hCbd : C * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ < ε / 2 := by
      calc C * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖
          ≤ (C + 1) * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hft (by positivity)
        _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
    linarith [hR t]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := hsplit ε hε
    have hbot := (Metric.tendsto_nhds.mp (freeSchrodinger_spatial_escape hn R ψ).2)
      (ε / (2 * (C + 1))) (by positivity)
    filter_upwards [hbot] with t hft
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hft ⊢
    have hCbd : C * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ < ε / 2 := by
      calc C * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖
          ≤ (C + 1) * ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hft (by positivity)
        _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
    linarith [hR t]

end FreeEscape

/-! ### Enss closed range and geometric asymptotic completeness -/

section EnssCompleteness

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The range of the isometric wave operator `Ω_+ = waveOpPosCLM U U₀ 1 hpos` is closed in `H`. -/
theorem enss_range_closed (U U₀ : UnitaryGroup H)
    (hpos : ∀ ψ : H, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ) :
    IsClosed (Set.range (waveOpPosCLM U U₀ 1 hpos)) := by
  let Ω := waveOpPosCLM U U₀ 1 hpos
  have hiso : Isometry Ω := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rw [waveOpPosCLM_apply]
    exact norm_waveLimitPos_id (hpos (x - y))
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu ht
  choose x hx using hu
  have hcauchy : CauchySeq x := by
    have hcu : CauchySeq u := ht.cauchySeq
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hiso.dist_eq (x m) (x n), hx m, hx n]
    exact hN m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΩx : Tendsto (fun k => Ω (x k)) atTop (𝓝 (Ω x₀)) :=
    (Ω.continuous.continuousAt (x := x₀)).tendsto.comp hx₀
  have hΩx' : Tendsto u atTop (𝓝 (Ω x₀)) := hΩx.congr fun k => hx k
  exact ⟨x₀, tendsto_nhds_unique hΩx' ht⟩

/-- **Enss geometric asymptotic completeness criterion**: if `Ω_+(U, U₀)` exists on all of `H`
and `ψ` admits a sequence `t_k` with `U(t_k) ψ = ψ_k^+ + ψ_k^- + r_k` where
`‖(Ω_+ - 1) ψ_k^+‖ → 0`, `‖ψ_k^-‖ → 0`, and `‖r_k‖ → 0`, then `ψ ∈ Set.range Ω_+`. -/
theorem enss_asymptotic_completeness (U U₀ : UnitaryGroup H)
    (hpos : ∀ ψ : H, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ)
    (ψ : H) (t : ℕ → ℝ) (ψp ψm r : ℕ → H)
    (hdecomp : ∀ k : ℕ, U (t k) ψ = ψp k + ψm k + r k)
    (hout : Tendsto (fun k => ‖waveOpPosCLM U U₀ 1 hpos (ψp k) - ψp k‖) atTop (𝓝 0))
    (hin : Tendsto (fun k => ‖ψm k‖) atTop (𝓝 0))
    (hrem : Tendsto (fun k => ‖r k‖) atTop (𝓝 0)) :
    ψ ∈ Set.range (waveOpPosCLM U U₀ 1 hpos) := by
  let Ω := waveOpPosCLM U U₀ 1 hpos
  have hmem : ∀ k : ℕ, U (-t k) (Ω (ψp k)) ∈ Set.range Ω := fun k => by
    refine ⟨U₀ (-t k) (ψp k), ?_⟩
    rw [waveOpPosCLM_apply, waveOpPosCLM_apply]
    exact (intertwining_waveLimitPos (-t k) (hpos (ψp k))).2
  have htend : Tendsto (fun k => U (-t k) (Ω (ψp k))) atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ k : ℕ, ‖U (-t k) (Ω (ψp k)) - ψ‖ ≤
        ‖Ω (ψp k) - ψp k‖ + ‖ψm k‖ + ‖r k‖ := fun k => by
      have heq : U (-t k) (Ω (ψp k)) - ψ =
          U (-t k) ((Ω (ψp k) - ψp k) - ψm k - r k) := by
        rw [map_sub, map_sub, map_sub]
        have hinv : U (-t k) (U (t k) ψ) = ψ := by
          rw [← U.map_add_apply, neg_add_cancel, U.map_zero]; rfl
        rw [← hinv, hdecomp k, map_add, map_add]; abel_nf
      rw [heq, U.norm_map]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have hsum : Tendsto (fun k => ‖Ω (ψp k) - ψp k‖ + ‖ψm k‖ + ‖r k‖) atTop (𝓝 0) := by
      simpa [Ω] using (hout.add hin).add hrem
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hsum
  exact (enss_range_closed U U₀ hpos).mem_of_tendsto htend (Eventually.of_forall hmem)

/-- **Theorem 1.4 (`thm:q3-enss-phase-space`)**: bundles free Schrödinger spatial escape from
balls, short-range potential decay along the free flow, closed range of `Ω_+`, Enss geometric
asymptotic completeness, and the RAGE compact-cutoff escape theorem. -/
theorem thm_enss_phase_space :
    (∀ {n : ℕ}, 0 < n → ∀ (R : ℝ) (ψ : L2 (Rn n)),
      Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => ‖indicatorBallCLM n R (freeSchrodinger n t ψ)‖) atBot (𝓝 0)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (V : Rn n → ℝ) (hV_meas : AEStronglyMeasurable V volume) {C : ℝ}
      (hC : 0 ≤ C) (hV_bd : ∀ x, |V x| ≤ C), Tendsto V (cocompact (Rn n)) (𝓝 0) →
      ∀ ψ : L2 (Rn n),
      Tendsto (fun t : ℝ =>
          ‖mulPotCLM V hV_meas hC (Eventually.of_forall hV_bd) (freeSchrodinger n t ψ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ =>
          ‖mulPotCLM V hV_meas hC (Eventually.of_forall hV_bd) (freeSchrodinger n t ψ)‖)
        atBot (𝓝 0)) ∧
    (∀ (U U₀ : UnitaryGroup H) (hpos : ∀ ψ : H, HasWaveLimitPos U U₀ (1 : H →L[ℂ] H) ψ),
      IsClosed (Set.range (waveOpPosCLM U U₀ 1 hpos)) ∧
      ∀ (ψ : H) (t : ℕ → ℝ) (ψp ψm r : ℕ → H),
        (∀ k : ℕ, U (t k) ψ = ψp k + ψm k + r k) →
        Tendsto (fun k => ‖waveOpPosCLM U U₀ 1 hpos (ψp k) - ψp k‖) atTop (𝓝 0) →
        Tendsto (fun k => ‖ψm k‖) atTop (𝓝 0) →
        Tendsto (fun k => ‖r k‖) atTop (𝓝 0) →
        ψ ∈ Set.range (waveOpPosCLM U U₀ 1 hpos)) ∧
    (∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {ψ : H},
      ψ ∈ continuousSubspace A → ∀ (K : H →L[ℂ] H), IsCompactOperator K →
      Tendsto (fun T : ℝ =>
        T⁻¹ * ∫ t in (0 : ℝ)..T, ‖K (unitaryGroupOfSelfAdjoint A hA t ψ)‖ ^ 2)
        atTop (𝓝 0)) :=
  ⟨fun hn R ψ => freeSchrodinger_spatial_escape hn R ψ,
   fun hn V hV_meas _ hC hV_bd hV_zero ψ =>
     freeSchrodinger_shortRange_tendsto_zero hn V hV_meas hC hV_bd hV_zero ψ,
   fun U U₀ hpos => ⟨enss_range_closed U U₀ hpos,
     fun ψ t ψp ψm r hd ho hi hr => enss_asymptotic_completeness U U₀ hpos ψ t ψp ψm r hd ho hi hr⟩,
   fun A hA _ hψ K hK => rage_theorem A hA hψ K hK⟩

end EnssCompleteness

end BotgeQuantum3Lean.Scattering
