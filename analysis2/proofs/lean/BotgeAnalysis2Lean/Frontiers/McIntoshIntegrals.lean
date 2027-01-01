/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.AKMBisectorial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.NumberTheory.ZetaValues

/-!
# Improper Integrals, Resolvent Calculus, and Balakrishnan Square Root (Part V, Frontier 5.4b-i)

Analytic foundation for `Frontiers/McIntoshCalculus.lean`:

* Elementary improper integrals on `(0, ∞)`:
  `∫₀^∞ s³ / (1 + s²)³ = 1 / 4`, `∫₀^∞ s³ / (1 + s²)⁴ = 1 / 12`,
  `∫₀^∞ s² / (1 + s²)³ = π / 16`, and `∫₀^∞ log ρ / (ρ² - 1) = π² / 4`.
* Generic Calderón FTC identity `calderon_ftc_of_hasDerivAt` and cubic limit
  `tendsto_cubic_resolvent`.
* `AKMData` resolvent algebra, operator-norm continuity, `HasDerivAt` for `P0` and `P1`,
  and strong limits at `0⁺` and `+∞`.
* Balakrishnan operators `sqrtInv0` (`L₀^{-1/2}`) and `sqrtBal` (`√(L₀)`), Frullani–Fubini
  identity `sqrtInv0_sq_eq`, and FTC bridge `bal_bridge_eq`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace ENNReal
open Filter Topology MeasureTheory Set Submodule

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Elementary improper integrals and truncation helper -/

/-- Dominated convergence of `∫ t in (k+1)⁻¹..(k+1), f t` to `∫ t in Ioi 0, f t`. -/
theorem tendsto_interval_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun k : ℕ => ∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ), f t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) :=
  (tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (Eventually.of_forall fun _ => hf.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    hf.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k0, hk0⟩ := exists_nat_gt (max t t⁻¹)
      filter_upwards [eventually_ge_atTop k0] with k hk
      have hkc : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hmem : t ∈ Ioc ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ) :=
        ⟨(inv_lt_comm₀ (by positivity) ht0).mpr (lt_of_le_of_lt (le_max_right t t⁻¹) (by linarith)),
         (lt_of_le_of_lt (le_max_left t t⁻¹) (by linarith)).le⟩
      exact (indicator_of_mem hmem f).symm)).congr fun k => by
    have hle : (k + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ) :=
      (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr fun x (hx : x ∈ Ioc _ _) => lt_trans (by positivity) hx.1]

/-- Elementary improper integral `∫ s in (0, ∞), s³ / (1 + s²)³ = 1 / 4`. -/
theorem integral_s3_div_one_add_sq_cube :
    ∫ s in Ioi (0 : ℝ), s ^ 3 / (1 + s ^ 2) ^ 3 = 1 / 4 := by
  let F : ℝ → ℝ := fun s => -(1 + 2 * s ^ 2) / (4 * (1 + s ^ 2) ^ 2)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s ^ 3 / (1 + s ^ 2) ^ 3) s := fun s _ => by
    have hd1 : HasDerivAt (fun x : ℝ => -(1 + 2 * x ^ 2)) (-(4 * s)) s := by
      convert (((hasDerivAt_pow 2 s).const_mul 2).const_add 1).neg using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ => 4 * (1 + x ^ 2) ^ 2) (16 * s * (1 + s ^ 2)) s := by
      convert (((hasDerivAt_pow 2 s).const_add 1).pow 2).const_mul 4 using 1; ring
    convert hd1.div hd2 (by positivity) using 1
    field_simp [show (1 + s ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have htend : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_eq_abs, show F s = -(1 + 2 * s ^ 2) / (4 * (1 + s ^ 2) ^ 2) from rfl,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + 2 * s ^ 2),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * (1 + s ^ 2) ^ 2), div_le_iff₀ (by positivity)]
      calc 1 + 2 * s ^ 2 ≤ 3 * s ^ 2 := by nlinarith
        _ = s⁻¹ * (3 * s ^ 3) := by field_simp [show s ≠ 0 by linarith]
        _ ≤ s⁻¹ * (4 * (1 + s ^ 2) ^ 2) := mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (s - 1)]) (by positivity))
      tendsto_inv_atTop_zero
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun s hs => by have : 0 < s := hs; positivity)
    htend]; simp [F]; norm_num

/-- Elementary improper integral `∫ s in (0, ∞), s³ / (1 + s²)⁴ = 1 / 12`. -/
theorem integral_s3_div_one_add_sq_fourth :
    ∫ s in Ioi (0 : ℝ), s ^ 3 / (1 + s ^ 2) ^ 4 = 1 / 12 := by
  let F : ℝ → ℝ := fun s => -(1 + 3 * s ^ 2) / (12 * (1 + s ^ 2) ^ 3)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s ^ 3 / (1 + s ^ 2) ^ 4) s := fun s _ => by
    have hd1 : HasDerivAt (fun x : ℝ => -(1 + 3 * x ^ 2)) (-(6 * s)) s := by
      convert (((hasDerivAt_pow 2 s).const_mul 3).const_add 1).neg using 1; ring
    have hd2 : HasDerivAt (fun x : ℝ => 12 * (1 + x ^ 2) ^ 3) (72 * s * (1 + s ^ 2) ^ 2) s := by
      convert (((hasDerivAt_pow 2 s).const_add 1).pow 3).const_mul 12 using 1; ring
    convert hd1.div hd2 (by positivity) using 1
    field_simp [show (1 + s ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have htend : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_eq_abs, show F s = -(1 + 3 * s ^ 2) / (12 * (1 + s ^ 2) ^ 3) from rfl,
        abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + 3 * s ^ 2),
        abs_of_pos (by positivity : (0 : ℝ) < 12 * (1 + s ^ 2) ^ 3), div_le_iff₀ (by positivity)]
      have h2 : s ^ 3 ≤ (1 + s ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by nlinarith [sq_nonneg (s - 1)]) 3
      calc 1 + 3 * s ^ 2 ≤ 4 * s ^ 2 := by nlinarith
        _ = s⁻¹ * (4 * s ^ 3) := by field_simp [show s ≠ 0 by linarith]
        _ ≤ s⁻¹ * (12 * (1 + s ^ 2) ^ 3) := mul_le_mul_of_nonneg_left
            (by linarith [show 0 ≤ s ^ 3 by positivity]) (by positivity))
      tendsto_inv_atTop_zero
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun s hs => by have : 0 < s := hs; positivity)
    htend]; simp [F]; norm_num

/-- Elementary improper integral `∫ s in (0, ∞), s² / (1 + s²)³ = π / 16`. -/
theorem integral_s2_div_one_add_sq_cube :
    ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + s ^ 2) ^ 3 = Real.pi / 16 := by
  let F : ℝ → ℝ := fun s => Real.arctan s / 8 + (s ^ 3 - s) / (8 * (1 + s ^ 2) ^ 2)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s ^ 2 / (1 + s ^ 2) ^ 3) s := fun s _ => by
    have hd1 : HasDerivAt (fun x : ℝ => Real.arctan x / 8) ((1 / (1 + s ^ 2)) / 8) s :=
      (Real.hasDerivAt_arctan s).div_const 8
    have hd2n : HasDerivAt (fun x : ℝ => x ^ 3 - x) (3 * s ^ 2 - 1) s := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      exact h1.sub (hasDerivAt_id s)
    have hd2d : HasDerivAt (fun x : ℝ => 8 * (1 + x ^ 2) ^ 2) (32 * s * (1 + s ^ 2)) s := by
      convert (((hasDerivAt_pow 2 s).const_add 1).pow 2).const_mul 8 using 1; ring
    convert hd1.add (hd2n.div hd2d (by positivity)) using 1
    field_simp [show (1 + s ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hrem : Tendsto (fun s : ℝ => (s ^ 3 - s) / (8 * (1 + s ^ 2) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by nlinarith [sq_nonneg (s - 1)]),
        abs_of_pos (by positivity : (0 : ℝ) < 8 * (1 + s ^ 2) ^ 2), div_le_iff₀ (by positivity)]
      calc s ^ 3 - s ≤ s ^ 3 := by linarith
        _ = s⁻¹ * s ^ 4 := by field_simp [show s ≠ 0 by linarith]
        _ ≤ s⁻¹ * (8 * (1 + s ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) (by positivity))
      tendsto_inv_atTop_zero
  have htend : Tendsto F atTop (𝓝 (Real.pi / 16)) := by
    have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).div_const 8
    simpa [F, div_div, show (2 : ℝ) * 8 = 16 by norm_num] using h1.add hrem
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun s _ => by positivity) htend]; simp [F]

private theorem hasSum_odd_inv_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hev : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    convert hz.mul_left (1 / 4 : ℝ) using 1
    · ext n; push_cast; ring
    · ring
  have hs_odd : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      (∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) :=
    (hz.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega).hasSum
  have hval : Real.pi ^ 2 / 24 + ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 =
      Real.pi ^ 2 / 6 := (HasSum.even_add_odd hev hs_odd).unique hz
  have hts : ∑' n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  rwa [hts] at hs_odd

private theorem lintegral_neg_log_mul_pow (n : ℕ) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)) =
      ENNReal.ofReal (1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  let m : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  let F : ℝ → ℝ := fun ρ => ρ ^ (2 * n + 1) * (1 - m * Real.log ρ) / m ^ 2
  have hderiv : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((-Real.log ρ) * ρ ^ (2 * n)) ρ := fun ρ hρ => by
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1)) (m * ρ ^ (2 * n)) ρ := by
      simpa [m, Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * n + 1) ρ
    have hd2 : HasDerivAt (fun x : ℝ => 1 - m * Real.log x) (-(m * ρ⁻¹)) ρ := by
      simpa using ((Real.hasDerivAt_log hρ.1.ne').const_mul m).const_sub 1
    convert (hd1.mul hd2).div_const (m ^ 2) using 1
    have hpow : ρ ^ (2 * n + 1) * ρ⁻¹ = ρ ^ (2 * n) := by rw [pow_succ]; field_simp [hρ.1.ne']
    have hnum : m * ρ ^ (2 * n) * (1 - m * Real.log ρ) + ρ ^ (2 * n + 1) * -(m * ρ⁻¹) =
        m ^ 2 * (-Real.log ρ * ρ ^ (2 * n)) := by
      calc _ = m ^ 2 * (-Real.log ρ * ρ ^ (2 * n)) +
              m * (ρ ^ (2 * n) - ρ ^ (2 * n + 1) * ρ⁻¹) := by ring
        _ = _ := by rw [hpow, sub_self, mul_zero, add_zero]
    rw [hnum]; field_simp [hm.ne']
  have htend0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => ρ ^ (2 * n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuous_pow (2 * n + 1) : Continuous fun x : ℝ => x ^ (2 * n + 1)).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hxp : Tendsto (fun ρ : ℝ => -Real.log (ρ ^ (2 * n + 1))) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
          (eventually_nhdsWithin_of_forall fun ρ hρ => pow_pos hρ _)))
    have h2 : Tendsto (fun ρ : ℝ => ρ ^ (2 * n + 1) * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h3 : Tendsto (fun ρ : ℝ =>
          -(m⁻¹ * ((-Real.log (ρ ^ (2 * n + 1))) * Real.exp (-(-Real.log (ρ ^ (2 * n + 1)))))))
          (𝓝[>] 0) (𝓝 0) := by simpa using ((hp.comp hxp).const_mul m⁻¹).neg
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      rw [neg_neg, Real.exp_log (pow_pos hρ.1 _), Real.log_pow]; simp only [m]; field_simp [hm.ne']
    exact (by simpa using (h1.sub (h2.const_mul m)).div_const (m ^ 2) :
      Tendsto (fun ρ => (ρ ^ (2 * n + 1) - m * (ρ ^ (2 * n + 1) * Real.log ρ)) / m ^ 2)
        (𝓝[>] 0) (𝓝 0)).congr fun ρ => by simp [F]; ring
  have hlin_seq : ∀ k : ℕ,
      ∫⁻ ρ in Ioo ((k + 2 : ℝ)⁻¹) 1, ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)) =
        ENNReal.ofReal (1 / m ^ 2 - F ((k + 2 : ℝ)⁻¹)) := fun k => by
    have hk : (k + 2 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    have hc : ContinuousOn (fun ρ : ℝ => (-Real.log ρ) * ρ ^ (2 * n)) (Icc ((k + 2 : ℝ)⁻¹) 1) :=
      ((Real.continuousOn_log.mono fun x (hx : x ∈ Icc _ _) =>
        (lt_of_lt_of_le hk.1 hx.1).ne').neg).mul (continuous_pow _).continuousOn
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
          mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (lt_trans hk.1 hρ.1).le hρ.2.le))
            (pow_nonneg (lt_trans hk.1 hρ.1).le _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk.2.le]
    have hFc : ContinuousOn F (Icc ((k + 2 : ℝ)⁻¹) 1) := fun x hx =>
      (((continuous_pow (2 * n + 1)).continuousAt.mul
        (continuousAt_const.sub (continuousAt_const.mul
          (Real.continuousAt_log (lt_of_lt_of_le hk.1 hx.1).ne')))).div_const _).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.2.le hFc
      (fun x hx => hderiv x ⟨lt_trans hk.1 hx.1, hx.2⟩) (hc.intervalIntegrable_of_Icc hk.2.le)]
    simp [F]
  have hmon : Monotone (fun k : ℕ => Ioo ((k + 2 : ℝ)⁻¹) (1 : ℝ)) := fun _ _ hab _ hx =>
    ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2))
      hx.1, hx.2⟩
  have hU : (⋃ k : ℕ, Ioo ((k + 2 : ℝ)⁻¹) (1 : ℝ)) = Ioo 0 1 := by
    ext x; simp only [mem_iUnion, mem_Ioo]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨lt_trans (by positivity) h1, h2⟩, fun ⟨hx0, hx1⟩ => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt x⁻¹
    exact ⟨k, by rw [inv_lt_comm₀ (by positivity) hx0]; linarith, hx1⟩
  have hmono : Tendsto (fun k : ℕ =>
      ∫⁻ ρ in Ioo ((k + 2 : ℝ)⁻¹) 1, ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)))
      atTop (𝓝 (∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)))) := by
    rw [← hU, setLIntegral_iUnion_of_directed
      (fun ρ => ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n))) hmon.directed_le]
    exact tendsto_atTop_iSup fun _ _ hab => lintegral_mono_set (hmon hab)
  have hseq_gt : Tendsto (fun k : ℕ => (k + 2 : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun k : ℕ => by simp only [mem_Ioi]; positivity)
  have hRHS : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / m ^ 2 - F ((k + 2 : ℝ)⁻¹)))
      atTop (𝓝 (ENNReal.ofReal (1 / m ^ 2))) := by
    have h2 := (htend0.comp hseq_gt).const_sub (1 / m ^ 2)
    rw [sub_zero] at h2
    exact (ENNReal.continuous_ofReal.tendsto (1 / m ^ 2)).comp h2
  exact tendsto_nhds_unique hmono (hRHS.congr fun k => (hlin_seq k).symm)

/-- Key Frullani weight integral: `∫ ρ in (0, ∞), log ρ / (ρ² - 1) = π² / 4`. -/
theorem integral_Ioi_log_div_sq_sub_one :
    ∫ ρ in Ioi (0 : ℝ), Real.log ρ / (ρ ^ 2 - 1) = Real.pi ^ 2 / 4 := by
  have h01_lin : ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log ρ) / (1 - ρ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2 / 8) := by
    have hpw : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((-Real.log ρ) / (1 - ρ ^ 2)) =
          ∑' n : ℕ, ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)) := fun ρ hρ => by
      have hs : HasSum (fun n : ℕ => (-Real.log ρ) * ρ ^ (2 * n))
          ((-Real.log ρ) / (1 - ρ ^ 2)) := by
        convert (hasSum_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith [hρ.1, hρ.2])).mul_left
          (-Real.log ρ) using 1
        · ext n; rw [← pow_mul]
        · ring
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hρ.1.le hρ.2.le))
          (pow_nonneg hρ.1.le _)) hs.summable]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpw]
    have hts := lintegral_tsum (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (f := fun n (ρ : ℝ) => ENNReal.ofReal ((-Real.log ρ) * ρ ^ (2 * n)))
      (fun n => (Measurable.aemeasurable (by
        have hm : Measurable (fun ρ : ℝ => (-Real.log ρ) * ρ ^ (2 * n)) :=
          Real.measurable_log.neg.mul (measurable_id.pow_const (2 * n))
        exact ENNReal.measurable_ofReal.comp hm)))
    rw [hts]; simp_rw [lintegral_neg_log_mul_pow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hasSum_odd_inv_sq.summable,
      hasSum_odd_inv_sq.tsum_eq]
  have hEq : EqOn (fun ρ : ℝ => Real.log ρ / (ρ ^ 2 - 1))
      (fun ρ : ℝ => (-Real.log ρ) / (1 - ρ ^ 2)) (Ioo 0 1) := fun ρ _ => by
    change Real.log ρ / (ρ ^ 2 - 1) = (-Real.log ρ) / (1 - ρ ^ 2)
    rw [show ρ ^ 2 - 1 = -(1 - ρ ^ 2) by ring, div_neg, neg_div]
  have h01_meas : AEStronglyMeasurable (fun ρ : ℝ => (-Real.log ρ) / (1 - ρ ^ 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Real.measurable_log.neg.div (measurable_const.sub (measurable_id.pow_const 2)))
      |>.aestronglyMeasurable
  have h01_nn : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (-Real.log ρ) / (1 - ρ ^ 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hρ.1.le hρ.2.le)) (by nlinarith [hρ.1, hρ.2])
  have h01_int : IntegrableOn (fun ρ : ℝ => Real.log ρ / (ρ ^ 2 - 1)) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun
      ⟨h01_meas, by rw [hasFiniteIntegral_iff_ofReal h01_nn, h01_lin]; exact ENNReal.ofReal_lt_top⟩
      hEq.symm measurableSet_Ioo
  have h01 : ∫ ρ in Ioo (0 : ℝ) 1, Real.log ρ / (ρ ^ 2 - 1) = Real.pi ^ 2 / 8 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hEq,
      integral_eq_lintegral_of_nonneg_ae h01_nn h01_meas, h01_lin,
      ENNReal.toReal_ofReal (by positivity)]
  have himg : Inv.inv '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨x, ⟨hx0, hx1⟩, h⟩ => h ▸ (one_lt_inv₀ hx0).mpr hx1,
      fun hy => ⟨y⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩⟩
  have hchg : ∀ x ∈ Ioo (0 : ℝ) 1,
      |-(x ^ 2)⁻¹| • (Real.log x⁻¹ / ((x⁻¹) ^ 2 - 1)) =
        Real.log x / (x ^ 2 - 1) := fun x hx => by
    have hpos : x ≠ 0 := hx.1.ne'
    have hne : x ^ 2 - 1 ≠ 0 := by nlinarith [hx.1, hx.2]
    rw [abs_neg, abs_inv, abs_of_pos (pow_pos hx.1 2), smul_eq_mul, Real.log_inv,
      show (x⁻¹) ^ 2 - 1 = -(x ^ 2 - 1) / x ^ 2 by field_simp [hpos]; ring]
    field_simp [hpos, hne]
  have h1inf_int : IntegrableOn (fun ρ : ℝ => Real.log ρ / (ρ ^ 2 - 1)) (Ioi (1 : ℝ)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) (fun _ _ _ _ h => inv_injective h)]
    exact h01_int.congr_fun (fun x hx => (hchg x hx).symm) measurableSet_Ioo
  have h1inf : ∫ ρ in Ioi (1 : ℝ), Real.log ρ / (ρ ^ 2 - 1) = Real.pi ^ 2 / 8 := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) (fun _ _ _ _ h => inv_injective h),
      setIntegral_congr_fun measurableSet_Ioo hchg, h01]
  have hsplit : Ioi (0 : ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    ae_eq_set.mpr ⟨measure_mono_null (fun x hx => by
      simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      exact le_antisymm hx.2.2 (hx.2.1 hx.1)) (measure_singleton (1 : ℝ)),
      measure_mono_null (fun x hx => absurd ((union_subset Ioo_subset_Ioi_self
        (Ioi_subset_Ioi zero_le_one)) hx.1) hx.2) measure_empty⟩
  rw [setIntegral_congr_set hsplit, setIntegral_union (disjoint_left.mpr fun (x : ℝ)
    (h1 : x ∈ Ioo 0 1) (h2 : x ∈ Ioi 1) => not_lt_of_ge h2.le h1.2)
    measurableSet_Ioi h01_int h1inf_int, h01, h1inf]; ring

/-! ### Part 2: Generic Calderón FTC -/

section GenericFTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real scalar multiplication on a complex module agrees with complex coercion. -/
theorem rsmul_eq_csmul' {V : Type*} [AddCommGroup V] [Module ℂ V] (r : ℝ) (v : V) :
    r • v = (r : ℂ) • v := by rw [← Complex.coe_smul]

private theorem isBilinear_clm_compC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => p.1.comp p.2) where
  add_left f₁ f₂ g := ContinuousLinearMap.add_comp f₁ f₂ g
  smul_left r f g := by ext x; rfl
  add_right f g₁ g₂ := ContinuousLinearMap.comp_add f g₁ g₂
  smul_right r f g := by
    ext x; change f (r • g x) = r • f (g x)
    rw [rsmul_eq_csmul', rsmul_eq_csmul', map_smul]
  bound := ⟨1, zero_lt_one, fun f g => by simpa using ContinuousLinearMap.opNorm_comp_le f g⟩

/-- Product rule for composition of `ℝ`-differentiable complex continuous linear maps. -/
theorem hasDerivAt_clm_compC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c d : ℝ → E →L[ℂ] E} {c' d' : E →L[ℂ] E} {x : ℝ}
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun y => (c y).comp (d y)) ((c x).comp d' + c'.comp (d x)) x := by
  have hB := (isBilinear_clm_compC (E := E)).hasFDerivAt (c x, d x)
  have hcomp := (hB.comp x (hc.hasFDerivAt.prodMk hd.hasFDerivAt)).hasDerivAt
  refine hcomp.congr_deriv ?_
  ext v
  simp [IsBoundedBilinearMap.deriv_apply, add_comm]

/-- Generic FTC Calderón identity for any resolvent family `P : ℝ → E →L[ℂ] E`
satisfying `P'(t) = -(2 / t) P(t) (I - P(t))` on `(0, ∞)`. -/
theorem calderon_ftc_of_hasDerivAt (P : ℝ → E →L[ℂ] E) (hcont : ContinuousOn P (Ioi 0))
    (hderiv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt P ((-(2 / t) : ℝ) • (P t).comp (ContinuousLinearMap.id ℂ E - P t)) t)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (12 : ℝ) • ∫ t in ε..R, t⁻¹ •
      ((P t).comp (ContinuousLinearMap.id ℂ E - P t)).comp
        ((P t).comp (ContinuousLinearMap.id ℂ E - P t)) =
      ((3 : ℝ) • P ε ^ 2 - (2 : ℝ) • P ε ^ 3) -
        ((3 : ℝ) • P R ^ 2 - (2 : ℝ) • P R ^ 3) := by
  let ψ : ℝ → E →L[ℂ] E := fun t => (P t).comp (ContinuousLinearMap.id ℂ E - P t)
  let G : ℝ → E →L[ℂ] E := fun t =>
    (3 : ℝ) • (P t).comp (P t) - (2 : ℝ) • ((P t).comp (P t)).comp (P t)
  have hd : ∀ t ∈ Icc ε R, HasDerivAt G (-(12 : ℝ) • (t⁻¹ • (ψ t).comp (ψ t))) t :=
    fun t ht => by
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hε ht.1).ne'
      have hP : HasDerivAt P ((-(2 / t) : ℝ) • ψ t) t := hderiv (lt_of_lt_of_le hε ht.1)
      have hP2 := hasDerivAt_clm_compC hP hP
      have hP3 := hasDerivAt_clm_compC hP2 hP
      convert (hP2.const_smul (3 : ℝ)).sub (hP3.const_smul (2 : ℝ)) using 1
      ext f
      have hsm : ∀ (r : ℝ) (v : E), P t (r • v) = r • P t v := fun r v => by
        rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
      simp only [ψ, smul_apply, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub, hsm]
      rw [smul_smul, show (-12 : ℝ) * t⁻¹ = -(12 / t) by field_simp [ht0]]
      let a : E := P t (P t f)
      let b : E := P t (P t (P t f))
      let c : E := P t (P t (P t (P t f)))
      change (-(12 / t)) • (a - b - (b - c)) =
        (3 : ℝ) • ((-(2 / t)) • (a - b) + (-(2 / t)) • (a - b)) -
          (2 : ℝ) • ((-(2 / t)) • (b - c) + ((-(2 / t)) • (b - c) + (-(2 / t)) • (b - c)))
      simp only [smul_sub, smul_add, smul_smul]
      have hc3 : (3 : ℝ) * -(2 / t) = -(6 / t) := by field_simp [ht0]; ring
      have hc2 : (2 : ℝ) * -(2 / t) = -(4 / t) := by field_simp [ht0]; ring
      rw [hc3, hc2]
      have hbc : ∀ x : E, (-(6 / t)) • x = (-(4 / t)) • x + (-(2 / t)) • x := fun x => by
        rw [← add_smul]; congr 1; ring
      have h12 : ∀ x : E, (-(12 / t)) • x = (-(6 / t)) • x + (-(6 / t)) • x := fun x => by
        rw [← add_smul]; congr 1; ring
      have h12' : ∀ x : E, (-(12 / t)) • x = (-(4 / t)) • x + ((-(4 / t)) • x + (-(4 / t)) • x) :=
        fun x => by rw [← add_smul, ← add_smul]; congr 1; ring
      rw [h12 a, h12 b, h12' c]
      have hb' : (-(6 / t)) • b + (-(6 / t)) • b =
          (-(4 / t)) • b + ((-(4 / t)) • b + (-(4 / t)) • b) :=
        (h12 b).symm.trans (h12' b)
      module
  have hB := (isBilinear_clm_compC (E := E)).continuous
  have hψc : ContinuousOn ψ (Ioi 0) :=
    hB.comp_continuousOn (hcont.prodMk (continuousOn_const.sub hcont))
  have hci : ContinuousOn (fun t : ℝ => (-(12 : ℝ)) • (t⁻¹ • (ψ t).comp (ψ t))) (Icc ε R) := by
    have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Icc ε R) :=
      continuousOn_id.inv₀ fun t (ht : t ∈ Icc ε R) => (lt_of_lt_of_le hε ht.1).ne'
    have hψm : ContinuousOn ψ (Icc ε R) :=
      hψc.mono fun t (ht : t ∈ Icc ε R) => lt_of_lt_of_le hε ht.1
    exact (continuousOn_const (c := (-(12 : ℝ)))).smul
      (hi.smul (hB.comp_continuousOn (hψm.prodMk hψm)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεR
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩) (hci.intervalIntegrable_of_Icc hεR)
  rw [intervalIntegral.integral_smul] at hftc
  have hGeq : ∀ s : ℝ, G s = (3 : ℝ) • P s ^ 2 - (2 : ℝ) • P s ^ 3 := fun s => by
    simp only [G, pow_succ, pow_zero, one_mul]; rfl
  have hneg := congrArg Neg.neg hftc
  rw [neg_smul, neg_neg, neg_sub] at hneg
  rw [hGeq ε, hGeq R] at hneg
  exact hneg

omit [CompleteSpace E] in
/-- Limit of `(3 P(ε)² - 2 P(ε)³) - (3 P(R)² - 2 P(R)³)` as `ε → 0⁺` and `R → +∞`. -/
theorem tendsto_cubic_resolvent (P : ℝ → E →L[ℂ] E) {MP : ℝ} (hMP : 0 ≤ MP)
    (hbd : ∀ t, ‖P t‖ ≤ MP) (x y : E)
    (h0 : Tendsto (fun t : ℝ => P t x) (𝓝[>] 0) (𝓝 x))
    (hT : Tendsto (fun t : ℝ => P t x) atTop (𝓝 y)) (hfix : ∀ t, P t y = y) :
    Tendsto (fun k : ℕ =>
      ((3 : ℝ) • P ((k + 1 : ℝ)⁻¹) ^ 2 - (2 : ℝ) • P ((k + 1 : ℝ)⁻¹) ^ 3) x -
      ((3 : ℝ) • P (k + 1 : ℝ) ^ 2 - (2 : ℝ) • P (k + 1 : ℝ) ^ 3) x) atTop (𝓝 (x - y)) := by
  have hε0 : Tendsto (fun k : ℕ => (k + 1 : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun k : ℕ => by simp only [mem_Ioi]; positivity)
  have hR : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hp0 : ∀ m : ℕ, Tendsto (fun t : ℝ => (P t ^ m) x) (𝓝[>] 0) (𝓝 x) := fun m => by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
        have hlim : Tendsto (fun t : ℝ => MP * ‖(P t ^ m) x - x‖ + ‖P t x - x‖) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ih).const_mul MP).add
            (tendsto_iff_norm_sub_tendsto_zero.mp h0)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun t => by
            rw [show (P t ^ (m + 1)) x - x = P t ((P t ^ m) x - x) + (P t x - x)
              by rw [pow_succ', map_sub]; change (P t) ((P t ^ m) x) - _ = _; abel]
            exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _))) le_rfl)) hlim)
  have hpT : ∀ m : ℕ, 1 ≤ m → Tendsto (fun t : ℝ => (P t ^ m) x) atTop (𝓝 y) := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hpow_y : ∀ (n : ℕ) (t : ℝ), (P t ^ n) y = y := fun n t => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [pow_succ']
          change (P t) ((P t ^ n) y) = y
          rw [ih, hfix t]
    have hlim : Tendsto (fun t : ℝ => MP ^ k * ‖P t x - y‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hT).const_mul (MP ^ k)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => by
        have hsub : (P t ^ (k + 1)) x - y = (P t ^ k) (P t x - y) := by
          rw [map_sub, hpow_y k t, pow_succ]; rfl
        rw [hsub]; clear hm hpow_y hlim hsub
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', pow_succ', mul_assoc]
            change ‖(P t) ((P t ^ k) (P t x - y))‖ ≤ _
            exact ((ContinuousLinearMap.le_opNorm (P t) _).trans
              (mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _))).trans
              (mul_le_mul_of_nonneg_left ih hMP)) hlim)
  have h1 : Tendsto (fun k : ℕ =>
      ((3 : ℝ) • P ((k + 1 : ℝ)⁻¹) ^ 2 - (2 : ℝ) • P ((k + 1 : ℝ)⁻¹) ^ 3) x) atTop (𝓝 x) := by
    have ha := ((continuous_const_smul (3 : ℝ)).tendsto x).comp ((hp0 2).comp hε0)
    have hb := ((continuous_const_smul (2 : ℝ)).tendsto x).comp ((hp0 3).comp hε0)
    simpa [show (3 : ℝ) • x - (2 : ℝ) • x = x by module] using ha.sub hb
  have h2 : Tendsto (fun k : ℕ =>
      ((3 : ℝ) • P (k + 1 : ℝ) ^ 2 - (2 : ℝ) • P (k + 1 : ℝ) ^ 3) x) atTop (𝓝 y) := by
    have ha := ((continuous_const_smul (3 : ℝ)).tendsto y).comp ((hpT 2 (by norm_num)).comp hR)
    have hb := ((continuous_const_smul (2 : ℝ)).tendsto y).comp ((hpT 3 (by norm_num)).comp hR)
    simpa [show (3 : ℝ) • y - (2 : ℝ) • y = y by module] using ha.sub hb
  exact h1.sub h2

end GenericFTC

/-! ### Part 3: AKM resolvent algebra, continuity, derivatives, and strong limits -/

namespace AKMData

variable {H₀ H₁ : Type*}
variable [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (D : AKMData H₀ H₁)

/-- Involution identity `D.adjoint.adjoint = D`. -/
theorem adjoint_adjoint : D.adjoint.adjoint = D := by cases D; simp [AKMData.adjoint]

private theorem P0Div_apply' {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.P0Div t v = (D.P0DivDom t v).val := by simp only [P0Div, dite_eq_left ht]; rfl

private theorem TP0Div_apply' {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.TP0Div t v = t • (D.P0DivDom t v).apply := by simp only [TP0Div, dite_eq_left ht]; rfl

private theorem graphDom_eq_of_form_eq {t : ℝ} (_ht : t ≠ 0) {u v : D.GraphDom}
    (h : ∀ w : D.GraphDom,
      ⟪w.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B u.apply⟫_ℂ =
      ⟪w.val, v.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B v.apply⟫_ℂ) : u = v := by
  let err := u - v
  have h0 : ⟪err.val, err.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪err.apply, D.B err.apply⟫_ℂ = 0 := by
    have hthis := h err
    change ⟪err.val, u.val - v.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪err.apply, D.B (u - v).apply⟫_ℂ = 0
    have hsub_app : (u - v).apply = u.apply - v.apply := GraphDom.apply_sub u v
    rw [hsub_app, map_sub, inner_sub_right, inner_sub_right]
    have herr_app : err.apply = u.apply - v.apply := hsub_app
    rw [herr_app] at hthis
    calc (⟪err.val, u.val⟫_ℂ - ⟪err.val, v.val⟫_ℂ) +
            (t ^ 2 : ℂ) * (⟪u.apply - v.apply, D.B u.apply⟫_ℂ -
              ⟪u.apply - v.apply, D.B v.apply⟫_ℂ)
        = (⟪err.val, u.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪u.apply - v.apply, D.B u.apply⟫_ℂ) -
            (⟪err.val, v.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪u.apply - v.apply, D.B v.apply⟫_ℂ) := by ring
      _ = 0 := sub_eq_zero.mpr hthis
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, ← Complex.ofReal_pow t 2,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have h1 : (⟪err.val, err.val⟫_ℂ).re = ‖err.val‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hacc := D.hacc err.apply
  have hnn : 0 ≤ D.κ * t ^ 2 * ‖err.apply‖ ^ 2 :=
    mul_nonneg (mul_nonneg D.hκ.le (sq_nonneg t)) (sq_nonneg _)
  have hv0 : ‖err.val‖ = 0 := by nlinarith [sq_nonneg t, norm_nonneg err.val]
  exact sub_eq_zero.mp (GraphDom.ext (norm_eq_zero.mp hv0))

/-- `P0Dom` depends only on `t²`. -/
theorem P0Dom_neg (t : ℝ) (f : H₀) : D.P0Dom (-t) f = D.P0Dom t f := by
  by_cases ht : t ≠ 0
  · refine (D.P0Dom_unique (neg_ne_zero.mpr ht) f fun w => ?_).symm
    have := D.P0Dom_spec ht f w
    rwa [show ((-t : ℝ) : ℂ) ^ 2 = ((t : ℝ) : ℂ) ^ 2 by push_cast; ring]
  · simp [P0Dom, ht]

/-- Fundamental resolvent identity: `t² P_t^0 - s² P_s^0 = (t² - s²) P_t^0 P_s^0`. -/
theorem P0_resolvent_id (t s : ℝ) :
    (t ^ 2 : ℂ) • D.P0 t - (s ^ 2 : ℂ) • D.P0 s =
      ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • (D.P0 t).comp (D.P0 s) := by
  by_cases ht : t ≠ 0
  · by_cases hs : s ≠ 0
    · ext f
      have hdom : (t ^ 2 : ℂ) • D.P0Dom t f - (s ^ 2 : ℂ) • D.P0Dom s f =
          ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • D.P0Dom t (D.P0 s f) :=
        D.graphDom_eq_of_form_eq ht fun w => by
          have ha := D.P0Dom_spec ht f w; have hb := D.P0Dom_spec hs f w
          have hc := D.P0Dom_spec ht (D.P0 s f) w
          change ⟪w.val, (t ^ 2 : ℂ) • (D.P0Dom t f).val - (s ^ 2 : ℂ) • (D.P0Dom s f).val⟫_ℂ +
              (t ^ 2 : ℂ) * ⟪w.apply, D.B ((t ^ 2 : ℂ) • D.P0Dom t f -
                (s ^ 2 : ℂ) • D.P0Dom s f).apply⟫_ℂ =
            ⟪w.val, ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • (D.P0Dom t (D.P0 s f)).val⟫_ℂ +
              (t ^ 2 : ℂ) * ⟪w.apply, D.B (((t ^ 2 - s ^ 2 : ℝ) : ℂ) •
                D.P0Dom t (D.P0 s f)).apply⟫_ℂ
          rw [GraphDom.apply_sub, GraphDom.apply_smul_complex, GraphDom.apply_smul_complex,
            GraphDom.apply_smul_complex, map_sub, map_smul, map_smul, map_smul,
            inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
            inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
          rw [D.P0_apply hs f] at hc ⊢
          push_cast at ha hb hc ⊢
          linear_combination ((t : ℂ) ^ 2) * ha - ((t : ℂ) ^ 2) * hb -
            ((t : ℂ) ^ 2 - (s : ℂ) ^ 2) * hc
      have hv := congrArg GraphDom.val hdom
      change (t ^ 2 : ℂ) • (D.P0Dom t f).val - (s ^ 2 : ℂ) • (D.P0Dom s f).val =
        ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • (D.P0Dom t (D.P0 s f)).val at hv
      rw [D.P0_apply hs f] at hv
      change (t ^ 2 : ℂ) • D.P0 t f - (s ^ 2 : ℂ) • D.P0 s f =
        ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • D.P0 t (D.P0 s f)
      rw [D.P0_apply ht (D.P0 s f), D.P0_apply hs f, D.P0_apply ht f]
      exact hv
    · push Not at hs; subst hs; ext f
      by_cases ht0 : t = 0 <;> simp [P0, ht0]
  · push Not at ht; subst ht; ext f
    by_cases hs0 : s = 0 <;> simp [P0, hs0]

/-- Difference resolvent identity: `P_t^0 - P_s^0 = ((s² - t²) / s²) • P_t^0 (I - P_s^0)`. -/
theorem P0_sub_P0 (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    D.P0 t - D.P0 s = (((s ^ 2 - t ^ 2) / s ^ 2 : ℝ) : ℂ) •
      (D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 s) := by
  have h1 : (s ^ 2 : ℂ) • (D.P0 t - D.P0 s) =
      ((s ^ 2 - t ^ 2 : ℝ) : ℂ) • (D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 s) := by
    ext f; have hf := congrArg (fun T : H₀ →L[ℂ] H₀ => T f) (D.P0_resolvent_id t s)
    simp only [sub_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub] at hf ⊢
    push_cast at hf ⊢
    have hf' : (s ^ 2 : ℂ) • (D.P0 t f - D.P0 s f) =
        ((s : ℂ) ^ 2 - (t : ℂ) ^ 2) • (D.P0 t f - D.P0 t (D.P0 s f)) := by
      have : (t ^ 2 : ℂ) • D.P0 t f - (s ^ 2 : ℂ) • D.P0 s f =
          ((t : ℂ) ^ 2 - (s : ℂ) ^ 2) • D.P0 t (D.P0 s f) := hf
      rw [smul_sub, smul_sub, sub_smul, sub_smul]
      rw [sub_smul] at this
      exact by linear_combination (norm := module) this
    exact hf'
  have hmul := congrArg (fun T : H₀ →L[ℂ] H₀ => (s ^ 2 : ℂ)⁻¹ • T) h1
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs)), one_smul,
    smul_smul] at hmul
  have hsc : (s ^ 2 : ℂ)⁻¹ * ((s ^ 2 - t ^ 2 : ℝ) : ℂ) = (((s ^ 2 - t ^ 2) / s ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs]
  rwa [hsc] at hmul

/-- Commutativity of `D.P0 t` and `D.P0 s`. -/
theorem P0_comm (t s : ℝ) : (D.P0 t).comp (D.P0 s) = (D.P0 s).comp (D.P0 t) := by
  by_cases hsq : t ^ 2 = s ^ 2
  · have heq : D.P0 t = D.P0 s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · rfl
      · by_cases hs : s ≠ 0
        · ext f; rw [D.P0_apply (neg_ne_zero.mpr hs), D.P0_apply hs, D.P0Dom_neg]
        · simp [P0, hs]
    rw [heq]
  · have hne : ((t ^ 2 - s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hsq)
    have h3 : ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • (D.P0 t).comp (D.P0 s) =
        ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • (D.P0 s).comp (D.P0 t) := by
      rw [← D.P0_resolvent_id t s,
        show ((t ^ 2 - s ^ 2 : ℝ) : ℂ) = -((s ^ 2 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        neg_smul, ← D.P0_resolvent_id s t, neg_sub]
    have h4 := congrArg (fun T : H₀ →L[ℂ] H₀ => ((t ^ 2 - s ^ 2 : ℝ) : ℂ)⁻¹ • T) h3
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at h4
    exact h4

/-- Symmetric resolvent identity: `b⁻² P_a (I - P_b) = a⁻² P_b (I - P_a)` for `a, b ≠ 0`. -/
theorem P0_comp_one_sub_P0_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b ^ 2)⁻¹ • (D.P0 a).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 b) =
      (a ^ 2)⁻¹ • (D.P0 b).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 a) := by
  have h1 : (a ^ 2 : ℂ) • (D.P0 a).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 b) =
      (b ^ 2 : ℂ) • (D.P0 b).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 a) := by
    ext f; have hr := congrArg (fun T : H₀ →L[ℂ] H₀ => T f) (D.P0_resolvent_id a b)
    have hc := congrArg (fun T : H₀ →L[ℂ] H₀ => T f) (D.P0_comm a b)
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub] at hr hc ⊢
    rw [hc] at hr; push_cast at hr ⊢
    rw [sub_smul] at hr; rw [smul_sub, smul_sub, hc]
    exact by linear_combination (norm := module) hr
  have h2 := congrArg (fun T : H₀ →L[ℂ] H₀ => ((a ^ 2 : ℂ) * (b ^ 2 : ℂ))⁻¹ • T) h1
  ext f; have hf := congrArg (fun T : H₀ →L[ℂ] H₀ => T f) h2
  simp only [FunLike.coe_smul, Pi.smul_apply] at hf ⊢
  rw [rsmul_eq_csmul', rsmul_eq_csmul']; rw [smul_smul, smul_smul] at hf
  have hac := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha)
  have hbc := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hb)
  have hc1 : (((b ^ 2)⁻¹ : ℝ) : ℂ) = ((a ^ 2 : ℂ) * (b ^ 2 : ℂ))⁻¹ * (a ^ 2 : ℂ) := by
    push_cast; field_simp [hac, hbc, ha, hb]
  have hc2 : (((a ^ 2)⁻¹ : ℝ) : ℂ) = ((a ^ 2 : ℂ) * (b ^ 2 : ℂ))⁻¹ * (b ^ 2 : ℂ) := by
    push_cast; field_simp [hac, hbc, ha, hb]
  rw [hc1, hc2]; exact hf

/-- Adjoint of `P0 t`: `(D.P0 t).adjoint = D.adjoint.P0 t`. -/
theorem P0_adjoint_eq (t : ℝ) : (D.P0 t).adjoint = D.adjoint.P0 t := by
  by_cases ht : t ≠ 0
  · ext f; apply ext_inner_left ℂ; intro g
    rw [ContinuousLinearMap.adjoint_inner_right, D.P0_apply ht g, D.adjoint.P0_apply ht f]
    have h2 := congrArg (starRingEnd ℂ)
      (D.adjoint.P0Dom_spec ht f ⟨(D.P0Dom t g).val, (D.P0Dom t g).mem⟩)
    simp only [map_add, map_mul, inner_conj_symm,
      show starRingEnd ℂ (t ^ 2 : ℂ) = (t ^ 2 : ℂ) by
        rw [show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]] at h2
    change ⟪(D.adjoint.P0Dom t f).val, (D.P0Dom t g).val⟫_ℂ +
      (t ^ 2 : ℂ) * ⟪D.B.adjoint (D.adjoint.P0Dom t f).apply, (D.P0Dom t g).apply⟫_ℂ =
      ⟪f, (D.P0Dom t g).val⟫_ℂ at h2
    rw [ContinuousLinearMap.adjoint_inner_left] at h2
    have heq := (D.P0Dom_spec ht g
      ⟨(D.adjoint.P0Dom t f).val, (D.adjoint.P0Dom t f).mem⟩).symm.trans h2
    have hc := congrArg (starRingEnd ℂ) heq
    simpa only [inner_conj_symm] using hc.symm
  · push Not at ht; subst ht
    rw [show D.P0 0 = ContinuousLinearMap.id ℂ H₀ by simp [P0],
      show D.adjoint.P0 0 = ContinuousLinearMap.id ℂ H₀ by simp [P0]]
    exact ContinuousLinearMap.adjoint_id

/-- Adjoint of `psi0 t`: `(D.psi0 t).adjoint = D.adjoint.psi0 t`. -/
theorem psi0_adjoint_eq (t : ℝ) : (D.psi0 t).adjoint = D.adjoint.psi0 t := by
  unfold psi0
  rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_id, D.P0_adjoint_eq t]
  ext f; simp

/-- Exact identity `Q₁(t) (T u) = t⁻¹ • (u - P_t^0 u)` for `u ∈ dom(T)` and `t ≠ 0`. -/
theorem Q1_comp_T_eq {t : ℝ} (ht : t ≠ 0) (u : D.GraphDom) :
    D.Q1 t u.apply = t⁻¹ • (u.val - D.P0 t u.val) := by
  have hdom : (t⁻¹ : ℂ) • (u - D.P0Dom t u.val) = D.P0DivDom t (D.B u.apply) :=
    D.P0DivDom_unique ht (D.B u.apply) fun w => by
      have hs := D.P0Dom_spec ht u.val w
      change ⟪w.val, (t⁻¹ : ℂ) • (u.val - (D.P0Dom t u.val).val)⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪w.apply, D.B ((t⁻¹ : ℂ) • (u - D.P0Dom t u.val)).apply⟫_ℂ = _
      rw [GraphDom.apply_smul_complex, GraphDom.apply_sub, map_smul, map_sub,
        inner_smul_right, inner_sub_right, inner_smul_right, inner_sub_right]
      field_simp [Complex.ofReal_ne_zero.mpr ht]; linear_combination -hs
  change D.P0Div t (D.B u.apply) = _
  rw [D.P0Div_apply' ht (D.B u.apply), ← hdom, D.P0_apply ht u.val]
  change (t⁻¹ : ℂ) • (u.val - (D.P0Dom t u.val).val) = t⁻¹ • (u.val - (D.P0Dom t u.val).val)
  exact (Complex.ofReal_inv t ▸ (rsmul_eq_csmul' t⁻¹ (u.val - (D.P0Dom t u.val).val)).symm)

/-- Intertwining identity `T (P_t^0 u) = P_t^1 (T u)` for `u ∈ dom(T)` and `t ≠ 0`. -/
theorem T_P0Dom_eq_P1 {t : ℝ} (ht : t ≠ 0) (u : D.GraphDom) :
    (D.P0Dom t u.val).apply = D.P1 t u.apply := by
  have hdom : u - D.P0Dom t u.val = (t : ℂ) • D.P0DivDom t (D.B u.apply) := by
    have h := D.P0DivDom_unique ht (D.B u.apply)
      (u := (t⁻¹ : ℂ) • (u - D.P0Dom t u.val)) fun w => by
      have hs := D.P0Dom_spec ht u.val w
      change ⟪w.val, (t⁻¹ : ℂ) • (u.val - (D.P0Dom t u.val).val)⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪w.apply, D.B ((t⁻¹ : ℂ) • (u - D.P0Dom t u.val)).apply⟫_ℂ = _
      rw [GraphDom.apply_smul_complex, GraphDom.apply_sub, map_smul, map_sub,
        inner_smul_right, inner_sub_right, inner_smul_right, inner_sub_right]
      field_simp [Complex.ofReal_ne_zero.mpr ht]; linear_combination -hs
    have h1 := congrArg (fun z : D.GraphDom => (t : ℂ) • z) h
    have hsm : (t : ℂ) • ((t⁻¹ : ℂ) • (u - D.P0Dom t u.val)) = u - D.P0Dom t u.val := by
      apply GraphDom.ext
      change (t : ℂ) • ((t⁻¹ : ℂ) • (u.val - (D.P0Dom t u.val).val)) = u.val - (D.P0Dom t u.val).val
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_smul]
    exact hsm.symm.trans h1
  have happ := congrArg GraphDom.apply hdom
  rw [GraphDom.apply_sub, GraphDom.apply_smul_complex, ← rsmul_eq_csmul'] at happ
  change (D.P0Dom t u.val).apply = u.apply - D.TP0Div t (D.B u.apply)
  rw [D.TP0Div_apply' ht (D.B u.apply)]
  exact eq_sub_of_add_eq' (eq_add_of_sub_eq happ).symm

/-- For `u ∈ ker(T)`, `P_t^0 u = u`. -/
theorem P0_eq_self_of_mem_kerT {u : H₀} (hu : u ∈ D.kerT) (t : ℝ) : D.P0 t u = u := by
  by_cases ht : t ≠ 0
  · obtain ⟨⟨u0, hu0⟩, hT0, rfl⟩ := hu
    have hdom : (⟨u0, hu0⟩ : D.GraphDom) = D.P0Dom t u0 := D.P0Dom_unique ht u0 fun w => by
      change ⟪w.val, u0⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.T.toFun ⟨u0, hu0⟩)⟫_ℂ = ⟪w.val, u0⟫_ℂ
      rw [show D.T.toFun ⟨u0, hu0⟩ = 0 from hT0, map_zero, inner_zero_right, mul_zero, add_zero]
    change D.P0 t u0 = u0
    rw [D.P0_apply ht u0, ← hdom]
  · simp [P0, ht]

/-- For `u ∈ ker(T)`, `ψ(t² L₀) u = 0`. -/
theorem psi0_eq_zero_of_mem_kerT {u : H₀} (hu : u ∈ D.kerT) (t : ℝ) : D.psi0 t u = 0 := by
  simp [psi0, D.P0_eq_self_of_mem_kerT hu t]

/-- Uniform bound `‖D.P0Div t‖ ≤ (2 √κ)⁻¹`. -/
theorem norm_P0Div_le (t : ℝ) : ‖D.P0Div t‖ ≤ (2 * Real.sqrt D.κ)⁻¹ := by
  by_cases ht : t ≠ 0
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [D.P0Div_apply' ht v]; exact D.P0Div_bound ht v
  · simp only [P0Div, dite_eq_right ht, norm_zero]; positivity

/-- Closedness of `ker(T)`. -/
theorem kerT_isClosed : IsClosed (D.kerT : Set H₀) := by
  have hpre : (D.kerT : Set H₀) = {x | (x, (0 : H₁)) ∈ D.T.graph} := by
    ext x; simp only [kerT, Set.mem_ofPred_eq, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, h, hu⟩, fun ⟨u, h, hu⟩ => ⟨u, hu, h⟩⟩
  rw [hpre]; exact D.hT_closed.preimage (continuous_id.prodMk continuous_const)

/-- `ker(T)` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionKerT : D.kerT.HasOrthogonalProjection :=
  haveI : CompleteSpace D.kerT := D.kerT_isClosed.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace D.kerT

/-- Orthogonal projection onto `(ker T)ᗮ`. -/
def projKerTOrth : H₀ →L[ℂ] H₀ :=
  ContinuousLinearMap.id ℂ H₀ - D.kerT.subtypeL.comp D.kerT.orthogonalProjectionOnto

/-- `projKerTOrth u ∈ (ker T)ᗮ` for all `u : H₀`. -/
theorem projKerTOrth_mem (u : H₀) : D.projKerTOrth u ∈ D.kerTᗮ := fun v hv => by
  change ⟪v, u - (D.kerT.orthogonalProjectionOnto u : H₀)⟫_ℂ = 0
  rw [inner_sub_right]
  have h : ⟪v, (D.kerT.orthogonalProjectionOnto u : H₀)⟫_ℂ = ⟪v, u⟫_ℂ :=
    D.kerT.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v, hv⟩ u
  rw [h, sub_self]

/-- `projKerTOrth` acts as identity on `(ker T)ᗮ`. -/
theorem projKerTOrth_eq_self {u : H₀} (hu : u ∈ D.kerTᗮ) : D.projKerTOrth u = u := by
  change u - (D.kerT.orthogonalProjectionOnto u : H₀) = u
  rw [D.kerT.orthogonalProjectionOnto_eq_zero_iff.mpr hu, Submodule.coe_zero, sub_zero]

/-- `D.psi0 t u ∈ (ker T)ᗮ` for all `u : H₀`. -/
theorem psi0_mem_kerTOrth (t : ℝ) (u : H₀) : D.psi0 t u ∈ D.kerTᗮ := fun v hv => by
  rw [← ContinuousLinearMap.adjoint_inner_left, D.psi0_adjoint_eq t,
    D.adjoint.psi0_eq_zero_of_mem_kerT hv t, inner_zero_left]

/-- Operator-norm continuity of `D.P0` on `(0, ∞)`. -/
theorem P0_continuousOn : ContinuousOn D.P0 (Ioi 0) := by
  intro s hs; have hs0 : s ≠ 0 := ne_of_gt hs
  have hbd : ∀ t : ℝ, ‖D.P0 t - D.P0 s‖ ≤ |(s ^ 2 - t ^ 2) / s ^ 2| * 2 := fun t => by
    rw [D.P0_sub_P0 t hs0, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (abs_nonneg _)
    have hid : ‖ContinuousLinearMap.id ℂ H₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hsub : ‖ContinuousLinearMap.id ℂ H₀ - D.P0 s‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [D.norm_P0_le s])
    nlinarith [D.norm_P0_le t, norm_nonneg (ContinuousLinearMap.id ℂ H₀ - D.P0 s)]
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have hc : Continuous (fun t : ℝ => |(s ^ 2 - t ^ 2) / s ^ 2| * 2) := by fun_prop
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using hc.tendsto s) ε hε
  exact ⟨δ, hδ, fun t _ hd => by
    rw [dist_eq_norm]; exact lt_of_le_of_lt (hbd t)
      (by simpa [Real.dist_eq, abs_of_nonneg (by positivity :
        0 ≤ |(s ^ 2 - t ^ 2) / s ^ 2| * 2)] using hlt hd)⟩

/-- Operator-norm continuity of `D.psi0` on `(0, ∞)`. -/
theorem psi0_continuousOn : ContinuousOn D.psi0 (Ioi 0) :=
  (isBilinear_clm_compC (E := H₀)).continuous.comp_continuousOn
    (D.P0_continuousOn.prodMk (continuousOn_const.sub D.P0_continuousOn))

private theorem P0DivDom_sub {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (v : H₁) :
    D.P0DivDom t v - D.P0DivDom s v =
      ((t - s) / t : ℝ) • D.P0DivDom t v +
        ((s ^ 2 - t ^ 2) / (t * s) : ℝ) • D.P0DivDom t (D.B (D.TP0Div s v)) :=
  D.graphDom_eq_of_form_eq ht fun w => by
    have ha1 := D.P0DivDom_spec ht v w; have ha2 := D.P0DivDom_spec hs v w
    have ha3 := D.P0DivDom_spec ht (D.B (D.TP0Div s v)) w
    have hTP : D.TP0Div s v = (s : ℂ) • (D.P0DivDom s v).apply := by
      rw [D.TP0Div_apply' hs v, rsmul_eq_csmul']
    have hTP_B : D.B (D.TP0Div s v) = (s : ℂ) • D.B (D.P0DivDom s v).apply := by
      rw [hTP, map_smul]
    let a : ℝ := (t - s) / t; let c : ℝ := (s ^ 2 - t ^ 2) / (t * s)
    change ⟪w.val, (D.P0DivDom t v).val - (D.P0DivDom s v).val⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0DivDom t v - D.P0DivDom s v).apply⟫_ℂ =
      ⟪w.val, a • (D.P0DivDom t v).val + c • (D.P0DivDom t (D.B (D.TP0Div s v))).val⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪w.apply, D.B (a • D.P0DivDom t v +
          c • D.P0DivDom t (D.B (D.TP0Div s v))).apply⟫_ℂ
    rw [GraphDom.apply_sub, GraphDom.apply_add, GraphDom.apply_smul_real,
      GraphDom.apply_smul_real, rsmul_eq_csmul' a, rsmul_eq_csmul' c,
      rsmul_eq_csmul' a, rsmul_eq_csmul' c, map_sub, map_add, map_smul, map_smul,
      inner_sub_right, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hcomb : (a : ℂ) * ((t : ℂ) * ⟪w.apply, v⟫_ℂ) +
        (c : ℂ) * ((t : ℂ) * ((s : ℂ) * ⟪w.apply, D.B (D.P0DivDom s v).apply⟫_ℂ)) =
        ((t : ℂ) - (s : ℂ)) * ⟪w.apply, v⟫_ℂ +
          ((s : ℂ) ^ 2 - (t : ℂ) ^ 2) * ⟪w.apply, D.B (D.P0DivDom s v).apply⟫_ℂ := by
      simp only [a, c]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr hs]
    rw [hTP_B] at ha3 ⊢
    rw [inner_smul_right] at ha3
    change ⟪w.val, (D.P0DivDom t v).val⟫_ℂ - ⟪w.val, (D.P0DivDom s v).val⟫_ℂ +
        (t ^ 2 : ℂ) * (⟪w.apply, D.B (D.P0DivDom t v).apply⟫_ℂ -
          ⟪w.apply, D.B (D.P0DivDom s v).apply⟫_ℂ) =
      (a : ℂ) * ⟪w.val, (D.P0DivDom t v).val⟫_ℂ +
        (c : ℂ) * ⟪w.val, (D.P0DivDom t ((s : ℂ) • D.B (D.P0DivDom s v).apply)).val⟫_ℂ +
        (t ^ 2 : ℂ) * ((a : ℂ) * ⟪w.apply, D.B (D.P0DivDom t v).apply⟫_ℂ +
          (c : ℂ) * ⟪w.apply, D.B (D.P0DivDom t ((s : ℂ) • D.B (D.P0DivDom s v).apply)).apply⟫_ℂ)
    linear_combination ha1 - ha2 - (a : ℂ) * ha1 - (c : ℂ) * ha3 - hcomb

/-- Operator-norm continuity of `D.P0Div` on `(0, ∞)`. -/
theorem P0Div_continuousOn : ContinuousOn D.P0Div (Ioi 0) := by
  intro s hs; have hs0 : s ≠ 0 := ne_of_gt hs
  let f : ℝ → ℝ := fun t => |t - s| / t * (2 * Real.sqrt D.κ)⁻¹ +
    |s ^ 2 - t ^ 2| / (t * s) * (D.M / (2 * Real.sqrt D.κ) * D.κ⁻¹)
  have hc : ContinuousAt f s :=
    (((Continuous.continuousAt (by fun_prop)).div continuousAt_id hs0).mul_const _).add
      (((Continuous.continuousAt (by fun_prop)).div (continuousAt_id.mul_const s)
        (mul_ne_zero hs0 hs0)).mul_const _)
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhds_nhds.mp (by simpa [f] using hc.tendsto) ε hε
  refine ⟨δ, hδ, fun t ht hd => ?_⟩
  have ht_pos : 0 < t := ht; have ht0 : t ≠ 0 := ht_pos.ne'
  have hM := D.hM_pos; have hκ := D.hκ
  have hEq : D.P0Div t - D.P0Div s = ((t - s) / t : ℝ) • D.P0Div t +
      ((s ^ 2 - t ^ 2) / (t * s) : ℝ) • (D.Q1 t).comp (D.TP0Div s) := by
    ext v; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Q1, D.P0Div_apply' ht0, D.P0Div_apply' hs0]
    exact congrArg GraphDom.val (D.P0DivDom_sub ht0 hs0 v)
  have hbd : ‖D.P0Div t - D.P0Div s‖ ≤ f t := by
    rw [hEq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (D.norm_P0Div_le t) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos hs)]
      have hs_pos : 0 < s := hs
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (D.norm_Q1_le t) (D.norm_TP0Div_le s) (norm_nonneg _)
          (div_nonneg hM.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))))
        (div_nonneg (abs_nonneg _) (mul_pos ht_pos hs_pos).le)
  have hf_nn : 0 ≤ f t := by
    have hs_pos : 0 < s := hs
    exact add_nonneg
      (mul_nonneg (div_nonneg (abs_nonneg _) ht_pos.le)
        (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
      (mul_nonneg (div_nonneg (abs_nonneg _) (mul_pos ht_pos hs_pos).le)
        (mul_nonneg (div_nonneg hM.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
          (inv_nonneg.mpr hκ.le)))
  have hlt' : f t < ε := by
    have h := hlt hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by simpa [f] using hf_nn)] at h
    simpa [f] using h
  rw [dist_eq_norm]; exact lt_of_le_of_lt hbd hlt'

/-- Operator-norm continuity of `D.Q1 = D.P0Div ∘ D.B` on `(0, ∞)`. -/
theorem Q1_continuousOn : ContinuousOn D.Q1 (Ioi 0) :=
  ((ContinuousLinearMap.compL ℂ H₁ H₁ H₀).flip D.B).continuous.comp_continuousOn
    D.P0Div_continuousOn

private theorem P1_sub_P1 {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) :
    D.P1 t - D.P1 s = -(((t - s) / t : ℝ) • (ContinuousLinearMap.id ℂ H₁ - D.P1 t) +
      ((t - s) / s : ℝ) • (ContinuousLinearMap.id ℂ H₁ - D.P1 s) +
      ((s ^ 2 - t ^ 2) / (t * s) : ℝ) •
        (ContinuousLinearMap.id ℂ H₁ - D.P1 t).comp (ContinuousLinearMap.id ℂ H₁ - D.P1 s)) := by
  ext v
  have hdom := congrArg GraphDom.apply (D.P0DivDom_sub ht hs (D.B v))
  rw [GraphDom.apply_sub, GraphDom.apply_add, GraphDom.apply_smul_real,
    GraphDom.apply_smul_real] at hdom
  have hm := congrArg (t • ·) hdom
  rw [smul_sub, smul_add, smul_comm t ((t - s) / t), smul_comm t ((s ^ 2 - t ^ 2) / (t * s))] at hm
  have hTP : ∀ r : ℝ, r ≠ 0 → ∀ w, r • (D.P0DivDom r (D.B w)).apply =
      (ContinuousLinearMap.id ℂ H₁ - D.P1 r) w := fun r hr w => by
    simp only [P1, sub_sub_cancel, ContinuousLinearMap.comp_apply, D.TP0Div_apply' hr]
  rw [show t • (D.P0DivDom s (D.B v)).apply = (t / s) • (s • (D.P0DivDom s (D.B v)).apply) by
      rw [smul_smul, div_mul_cancel₀ t hs], hTP t ht v, hTP s hs v,
    show D.TP0Div s (D.B v) = (ContinuousLinearMap.id ℂ H₁ - D.P1 s) v by
      rw [D.TP0Div_apply' hs, hTP s hs v],
    hTP t ht ((ContinuousLinearMap.id ℂ H₁ - D.P1 s) v)] at hm
  simp only [sub_apply, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hm ⊢
  rw [show D.P1 t v - D.P1 s v = -((v - D.P1 t v) - (v - D.P1 s v)) by abel,
    show v - D.P1 t v - (v - D.P1 s v) =
      (v - D.P1 t v - (t / s) • (v - D.P1 s v)) + (t / s - 1) • (v - D.P1 s v) by
      rw [sub_smul, one_smul]; abel, hm, show t / s - 1 = (t - s) / s by field_simp [hs]]
  simp only [neg_add, sub_eq_add_neg]
  abel

/-- Operator-norm continuity of `D.P1` on `(0, ∞)`. -/
theorem P1_continuousOn : ContinuousOn D.P1 (Ioi 0) := by
  intro s hs; have hs0 : s ≠ 0 := ne_of_gt hs; let MP := 1 + D.M / D.κ
  have hM := D.hM_pos; have hκ := D.hκ
  let f : ℝ → ℝ := fun t => (|t - s| / t + |t - s| / s) * (1 + MP) +
    |s ^ 2 - t ^ 2| / (t * s) * (1 + MP) ^ 2
  have hc : ContinuousAt f s :=
    ((((Continuous.continuousAt (by fun_prop)).div continuousAt_id hs0).add
      ((Continuous.continuousAt (by fun_prop)).div_const s)).mul_const _).add
      (((Continuous.continuousAt (by fun_prop)).div (continuousAt_id.mul_const s)
        (mul_ne_zero hs0 hs0)).mul_const _)
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhds_nhds.mp (by simpa [f] using hc.tendsto) ε hε
  refine ⟨δ, hδ, fun t ht hd => ?_⟩
  have ht_pos : 0 < t := ht
  have hn : ∀ r : ℝ, ‖ContinuousLinearMap.id ℂ H₁ - D.P1 r‖ ≤ 1 + MP := fun r =>
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (D.norm_P1_le r))
  have hMP_nn : 0 ≤ MP := add_nonneg zero_le_one (div_nonneg hM.le hκ.le)
  have hs_pos : 0 < s := hs
  have hbd : ‖D.P1 t - D.P1 s‖ ≤ f t := by
    rw [D.P1_sub_P1 ht_pos.ne' hs0, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [add_mul]; refine add_le_add ?_ ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_left (hn t) (div_nonneg (abs_nonneg _) ht_pos.le)
      · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_left (hn s) (div_nonneg (abs_nonneg _) hs_pos.le)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos hs_pos)]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [sq]; exact mul_le_mul (hn t) (hn s) (norm_nonneg _) (by linarith)))
        (div_nonneg (abs_nonneg _) (mul_pos ht_pos hs_pos).le)
  have hf_nn : 0 ≤ f t :=
    add_nonneg (mul_nonneg (add_nonneg (div_nonneg (abs_nonneg _) ht_pos.le)
      (div_nonneg (abs_nonneg _) hs_pos.le)) (by linarith))
      (mul_nonneg (div_nonneg (abs_nonneg _) (mul_pos ht_pos hs_pos).le) (sq_nonneg _))
  have hlt' : f t < ε := by
    have h := hlt hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by simpa [f] using hf_nn)] at h
    simpa [f] using h
  rw [dist_eq_norm]; exact lt_of_le_of_lt hbd hlt'

/-- Exact operator-norm derivative `d/dt P_t^0 = -(2 / t) ψ(t² L₀)` for `t > 0`. -/
theorem hasDerivAt_P0 {t : ℝ} (ht : 0 < t) :
    HasDerivAt D.P0 ((-(2 / t) : ℝ) • D.psi0 t) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht; rw [hasDerivAt_iff_tendsto_slope]
  have hs1 : Tendsto (fun s : ℝ => -((s + t) / t ^ 2)) (𝓝[≠] t) (𝓝 (-(2 / t))) := by
    have hc : Continuous (fun s : ℝ => -((s + t) / t ^ 2)) := by fun_prop
    simpa [show -((t + t) / t ^ 2) = -(2 / t) by field_simp [ht0]; ring] using
      (hc.tendsto t).mono_left nhdsWithin_le_nhds
  have hs2 : Tendsto D.P0 (𝓝[≠] t) (𝓝 (D.P0 t)) :=
    (D.P0_continuousOn.continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
  refine (hs1.smul (((ContinuousLinearMap.compL ℂ H₀ H₀ H₀ |>.flip
    (ContinuousLinearMap.id ℂ H₀ - D.P0 t)).continuous.tendsto _).comp hs2)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s _ hne
  rw [slope_def_module, D.P0_sub_P0 s ht0]
  change _ = ((s - t)⁻¹ : ℝ) • ((((t ^ 2 - s ^ 2) / t ^ 2 : ℝ) : ℂ) •
    (D.P0 s).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 t))
  rw [← rsmul_eq_csmul', smul_smul]
  congr 1; field_simp [sub_ne_zero.mpr hne, ht0]; ring

/-- Exact operator-norm derivative `d/dt P_t^1 = -(2 / t) P_t^1 (I - P_t^1)` for `t > 0`. -/
theorem hasDerivAt_P1 {t : ℝ} (ht : 0 < t) :
    HasDerivAt D.P1 ((-(2 / t) : ℝ) • (D.P1 t).comp (ContinuousLinearMap.id ℂ H₁ - D.P1 t)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht; rw [hasDerivAt_iff_tendsto_slope]
  let Q : ℝ → H₁ →L[ℂ] H₁ := fun s => ContinuousLinearMap.id ℂ H₁ - D.P1 s
  have hQ_lim : Tendsto Q (𝓝[≠] t) (𝓝 (Q t)) := tendsto_const_nhds.sub
    ((D.P1_continuousOn.continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds)
  have h1 : Tendsto (fun s : ℝ => -(s⁻¹ • Q s + t⁻¹ • Q t -
      ((t + s) / (s * t)) • (Q s).comp (Q t))) (𝓝[≠] t)
      (𝓝 (-(t⁻¹ • Q t + t⁻¹ • Q t - (2 / t) • (Q t).comp (Q t)))) := by
    have ha := ((continuousAt_id.inv₀ ht0).tendsto.mono_left nhdsWithin_le_nhds).smul hQ_lim
    have hb : Tendsto (fun s : ℝ => (t + s) / (s * t)) (𝓝[≠] t) (𝓝 (2 / t)) := by
      have hc : ContinuousAt (fun s : ℝ => (t + s) / (s * t)) t :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_id.mul_const t)
          (mul_ne_zero ht0 ht0)
      simpa [show (t + t) / (t * t) = 2 / t by field_simp [ht0]; ring] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ((ha.add tendsto_const_nhds).sub (hb.smul
      (((ContinuousLinearMap.compL ℂ H₁ H₁ H₁ |>.flip (Q t)).continuous.tendsto _).comp
        hQ_lim))).neg
  have hlim_eq : -(t⁻¹ • Q t + t⁻¹ • Q t - (2 / t) • (Q t).comp (Q t)) =
      (-(2 / t) : ℝ) • (D.P1 t).comp (Q t) := by
    ext v; simp only [Q, neg_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
    rw [show t⁻¹ • (v - D.P1 t v) + t⁻¹ • (v - D.P1 t v) = (2 / t) • (v - D.P1 t v) by
      rw [← add_smul]; congr 1; ring, ← smul_sub, neg_smul]
    congr 1; congr 1; abel
  rw [hlim_eq] at h1; refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s hs hne
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [slope_def_module, D.P1_sub_P1 hs0 ht0, smul_neg]
  congr 1; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hd : s - t ≠ 0 := sub_ne_zero.mpr hne
  rw [show (s - t)⁻¹ * ((s - t) / s) = s⁻¹ by field_simp [hd, hs0],
    show (s - t)⁻¹ * ((s - t) / t) = t⁻¹ by field_simp [hd, ht0],
    show (s - t)⁻¹ * ((t ^ 2 - s ^ 2) / (s * t)) = -((t + s) / (s * t)) by
      field_simp [hd, hs0, ht0]; ring, neg_smul, sub_eq_add_neg]

/-- Strong limit `P_t^0 u → u` as `t → 0⁺` for all `u : H₀`. -/
theorem tendsto_P0_zero (u : H₀) : Tendsto (fun t : ℝ => D.P0 t u) (𝓝[>] 0) (𝓝 u) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨v, hv_dist, hv_dom⟩ := Metric.dense_iff.mp D.hT_dense u (ε / 3) (by positivity)
  let vg : D.GraphDom := ⟨v, hv_dom⟩
  let C := D.M / (2 * Real.sqrt D.κ) * ‖vg.apply‖ + 1
  have hC : 0 < C := by have := D.hM_pos; have := D.hκ; positivity
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / (3 * C))] with t ht
  have hv_bd : ‖D.P0 t v - v‖ < ε / 3 := by
    rw [norm_sub_rev, show v - D.P0 t v = t • D.Q1 t vg.apply by
      rw [D.Q1_comp_T_eq ht.1.ne' vg, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul],
      norm_smul, Real.norm_of_nonneg ht.1.le]
    have hQ := (ContinuousLinearMap.le_opNorm (D.Q1 t) vg.apply).trans
      (mul_le_mul_of_nonneg_right (D.norm_Q1_le t) (norm_nonneg _))
    calc t * ‖D.Q1 t vg.apply‖ ≤ t * C := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
      _ < ε / 3 := by have := ht.2; rw [lt_div_iff₀ (by positivity : 0 < 3 * C)] at this; linarith
  rw [dist_eq_norm, show D.P0 t u - u = D.P0 t (u - v) + (D.P0 t v - v) + (v - u) by
    rw [map_sub]; abel]
  have hP := (ContinuousLinearMap.le_opNorm (D.P0 t) (u - v)).trans
    (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg _))
  have hvu : ‖u - v‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hv_dist
  calc _ ≤ (‖D.P0 t (u - v)‖ + ‖D.P0 t v - v‖) + ‖v - u‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by rw [norm_sub_rev v u]; linarith

/-- Strong limit `P_t^0 u → 0` as `t → +∞` for all `u ∈ (ker T)ᗮ`. -/
theorem tendsto_P0_atTop_of_mem_orth {u : H₀} (hu : u ∈ D.kerTᗮ) :
    Tendsto (fun t : ℝ => D.P0 t u) atTop (𝓝 0) := by
  let R : Submodule ℂ H₀ :=
    { carrier := {w | ∃ v : H₁, ∀ z : D.GraphDom, ⟪z.apply, D.B v⟫_ℂ = ⟪z.val, w⟫_ℂ}
      add_mem' := fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ =>
        ⟨v₁ + v₂, fun z => by rw [map_add, inner_add_right, inner_add_right, h₁ z, h₂ z]⟩
      zero_mem' := ⟨0, fun _ => by simp⟩
      smul_mem' := fun c _ ⟨v, hv⟩ =>
        ⟨c • v, fun z => by rw [map_smul, inner_smul_right, inner_smul_right, hv z]⟩ }
  have hcl : R.topologicalClosure = D.kerTᗮ := by
    have hsub : R.topologicalClosure ≤ D.kerTᗮ :=
      Submodule.topologicalClosure_minimal _ (fun w ⟨v, hv⟩ z hz => by
        obtain ⟨⟨z0, hz0⟩, hT0, hze⟩ := hz; subst hze
        have h := hv ⟨z0, hz0⟩
        rw [show (⟨z0, hz0⟩ : D.GraphDom).apply = D.T.toFun ⟨z0, hz0⟩ from rfl,
          show D.T.toFun ⟨z0, hz0⟩ = 0 from hT0, inner_zero_left] at h
        exact h.symm) (Submodule.isClosed_orthogonal _)
    exact le_antisymm hsub fun x hx => by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
        (D.akm_hodge_splitting.1.2.symm ▸ Submodule.mem_top (x := x))
      have ha0 : a = 0 := inner_self_eq_zero.mp
        ((by simpa [← hab] using D.kerTᗮ.sub_mem hx (hsub hb) : a ∈ D.kerTᗮ) a ha)
      rw [← hab, ha0, zero_add]; exact hb
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨w, ⟨v, hv⟩, hw_dist⟩ := Metric.mem_closure_iff.mp (hcl.symm ▸ hu) (ε / 2) (by positivity)
  let C := (2 * Real.sqrt D.κ)⁻¹ * ‖D.B v‖ + 1
  filter_upwards [eventually_gt_atTop (max 0 (2 * C / ε))] with t ht
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hdom : D.P0Dom t w = (t⁻¹ : ℂ) • D.P0DivDom t (D.B v) :=
    (D.P0Dom_unique ht_pos.ne' w fun z => by
      have hs := D.P0DivDom_spec ht_pos.ne' (D.B v) z
      change ⟪z.val, (t⁻¹ : ℂ) • (D.P0DivDom t (D.B v)).val⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪z.apply, D.B ((t⁻¹ : ℂ) • D.P0DivDom t (D.B v)).apply⟫_ℂ = ⟪z.val, w⟫_ℂ
      rw [GraphDom.apply_smul_complex, map_smul, inner_smul_right, inner_smul_right, ← hv z]
      field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne']; linear_combination hs).symm
  have hw_bd : ‖D.P0 t w‖ < ε / 2 := by
    rw [D.P0_apply ht_pos.ne' w, hdom]
    change ‖(t⁻¹ : ℂ) • (D.P0DivDom t (D.B v)).val‖ < ε / 2
    rw [← D.P0Div_apply' ht_pos.ne' (D.B v),
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hP := (ContinuousLinearMap.le_opNorm (D.P0Div t) (D.B v)).trans
      (mul_le_mul_of_nonneg_right (D.norm_P0Div_le t) (norm_nonneg _))
    have ht_big : 2 * C / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
    calc t⁻¹ * ‖D.P0Div t (D.B v)‖ ≤ t⁻¹ * C :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < ε / 2 := by
          rw [inv_mul_eq_div, div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
          rw [div_lt_iff₀ hε] at ht_big; linarith
  rw [dist_zero_right, show D.P0 t u = D.P0 t (u - w) + D.P0 t w by rw [map_sub]; abel]
  have hP := (ContinuousLinearMap.le_opNorm (D.P0 t) (u - w)).trans
    (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg _))
  exact lt_of_le_of_lt (norm_add_le _ _)
    (by linarith [show ‖u - w‖ < ε / 2 by simpa [dist_eq_norm] using hw_dist])

/-- Strong limit `P_t^1 v → v` as `t → 0⁺` for all `v ∈ cl(R(T))`. -/
theorem tendsto_P1_zero_of_mem_clRangeT {v : H₁} (hv : v ∈ D.clRangeT) :
    Tendsto (fun t : ℝ => D.P1 t v) (𝓝[>] 0) (𝓝 v) := by
  let S : Submodule ℂ H₁ :=
    { carrier := {y | ∃ (u : D.GraphDom) (f : H₀),
        y = u.apply ∧ ∀ w : D.GraphDom, ⟪w.apply, D.B u.apply⟫_ℂ = ⟪w.val, f⟫_ℂ}
      add_mem' := fun ⟨u₁, f₁, h₁, hf₁⟩ ⟨u₂, f₂, h₂, hf₂⟩ =>
        ⟨u₁ + u₂, f₁ + f₂, by rw [h₁, h₂, GraphDom.apply_add],
          fun w => by rw [GraphDom.apply_add, map_add, inner_add_right, inner_add_right,
            hf₁ w, hf₂ w]⟩
      zero_mem' := ⟨0, 0, by simp, fun _ => by simp⟩
      smul_mem' := fun c _ ⟨u, f, h, hf⟩ =>
        ⟨c • u, c • f, by rw [h, GraphDom.apply_smul_complex],
          fun w => by rw [GraphDom.apply_smul_complex, map_smul, inner_smul_right,
            inner_smul_right, hf w]⟩ }
  have hS_dense : D.clRangeT ≤ S.topologicalClosure := by
    rw [show S.topologicalClosure = (Sᗮ)ᗮ from
      (Submodule.orthogonal_orthogonal_eq_closure (K := S)).symm]
    intro y hy w hw
    have hz : D.adjoint.P0DivDom 1 w = 0 := GraphDom.ext (ext_inner_left ℂ fun f => by
      let u := D.P0Dom 1 f
      have hu_mem : u.apply ∈ S := ⟨u, f - u.val, rfl, fun z => by
        have hs := D.P0Dom_spec one_ne_zero f z
        rw [inner_sub_right]
        change ⟪z.apply, D.B u.apply⟫_ℂ = ⟪z.val, f⟫_ℂ - ⟪z.val, u.val⟫_ℂ
        change ⟪z.val, u.val⟫_ℂ + (1 : ℂ) ^ 2 * ⟪z.apply, D.B u.apply⟫_ℂ = ⟪z.val, f⟫_ℂ at hs
        rw [one_pow, one_mul] at hs
        exact eq_sub_of_add_eq' hs⟩
      have hsc := congrArg (starRingEnd ℂ)
        (D.P0Dom_spec one_ne_zero f ⟨(D.adjoint.P0DivDom 1 w).val, (D.adjoint.P0DivDom 1 w).mem⟩)
      simp only [map_add, inner_conj_symm, one_pow, one_mul, Complex.ofReal_one] at hsc
      have hB : ⟪D.B u.apply, (D.adjoint.P0DivDom 1 w).apply⟫_ℂ =
          ⟪u.apply, D.B.adjoint (D.adjoint.P0DivDom 1 w).apply⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right D.B u.apply (D.adjoint.P0DivDom 1 w).apply).symm
      change ⟪u.val, (D.adjoint.P0DivDom 1 w).val⟫_ℂ +
        ⟪D.B u.apply, (D.adjoint.P0DivDom 1 w).apply⟫_ℂ =
        ⟪f, (D.adjoint.P0DivDom 1 w).val⟫_ℂ at hsc
      rw [hB] at hsc
      have heq : ⟪(D.adjoint.P0DivDom 1 w).val, f⟫_ℂ = ⟪u.apply, w⟫_ℂ := by
        have h1 := D.adjoint.P0DivDom_spec one_ne_zero w ⟨u.val, u.mem⟩
        simp only [one_pow, one_mul, Complex.ofReal_one] at h1
        have h4 : ⟪f, (D.adjoint.P0DivDom 1 w).val⟫_ℂ = ⟪u.apply, w⟫_ℂ := hsc.symm.trans h1
        have h5 : ⟪f, (D.adjoint.P0DivDom 1 w).val⟫_ℂ = 0 := h4.trans (hw _ hu_mem)
        have h6 : ⟪(D.adjoint.P0DivDom 1 w).val, f⟫_ℂ = 0 := by
          rw [← inner_conj_symm, h5, map_zero]
        exact h6.trans (hw _ hu_mem).symm
      rw [← inner_conj_symm, heq, hw _ hu_mem, map_zero]
      exact (inner_zero_right f).symm)
    let K_w : Submodule ℂ H₁ := (Submodule.span ℂ {w})ᗮ
    have hcl_w : D.clRangeT ≤ K_w :=
      Submodule.topologicalClosure_minimal (LinearMap.range D.T.toFun) (by
        intro y hy
        obtain ⟨z, rfl⟩ := hy
        have h0 : ⟪D.T.toFun z, w⟫_ℂ = 0 := by
          have hs0 := D.adjoint.P0DivDom_spec one_ne_zero w ⟨z.val, z.mem⟩
          rw [hz] at hs0
          have hs1 : ⟪(⟨z.val, z.mem⟩ : D.adjoint.GraphDom).apply, w⟫_ℂ = 0 := by
            simpa only [one_pow, one_mul, Complex.ofReal_one,
              show (0 : D.adjoint.GraphDom).val = 0 from rfl,
              GraphDom.apply_zero, map_zero, inner_zero_right, mul_zero, add_zero] using hs0.symm
          exact hs1
        intro x hx
        refine Submodule.span_induction (fun v hv => by
          rw [Set.mem_singleton_iff.mp hv, ← inner_conj_symm, h0, map_zero])
          (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hx)
        (Submodule.isClosed_orthogonal _)
    exact hcl_w hy w (Submodule.subset_span rfl)
  rw [Metric.tendsto_nhds]; intro ε hε; let MP := 1 + D.M / D.κ
  have hMP : 0 < MP := by have := D.hM_pos; have := D.hκ; positivity
  obtain ⟨_, ⟨u, f, rfl, hf⟩, hy_dist⟩ :=
    Metric.mem_closure_iff.mp (hS_dense hv) (ε / (2 * (MP + 1))) (by positivity)
  let C := (Real.sqrt D.κ)⁻¹ * ‖f‖ + 1
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / (2 * C))] with t ht
  have hdom : D.P0DivDom t (D.B u.apply) = (t : ℂ) • D.P0Dom t f :=
    (D.P0DivDom_unique ht.1.ne' (D.B u.apply) fun w => by
      have hs := D.P0Dom_spec ht.1.ne' f w
      change ⟪w.val, (t : ℂ) • (D.P0Dom t f).val⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪w.apply, D.B ((t : ℂ) • D.P0Dom t f).apply⟫_ℂ = _
      rw [GraphDom.apply_smul_complex, map_smul, inner_smul_right, inner_smul_right, hf w]
      linear_combination (t : ℂ) * hs).symm
  have hP1y : ‖D.P1 t u.apply - u.apply‖ < ε / 2 := by
    change ‖u.apply - D.TP0Div t (D.B u.apply) - u.apply‖ < _
    rw [sub_sub_cancel_left, norm_neg,
      show D.TP0Div t (D.B u.apply) = t • (D.P0DivDom t (D.B u.apply)).apply by
        simp only [TP0Div, dite_eq_left ht.1.ne']; rfl,
      hdom, GraphDom.apply_smul_complex, ← rsmul_eq_csmul',
      show t • (D.P0Dom t f).apply = D.Q0 t f from (D.Q0_apply ht.1.ne' f).symm,
      norm_smul, Real.norm_of_nonneg ht.1.le]
    have hQ := (ContinuousLinearMap.le_opNorm (D.Q0 t) f).trans
      (mul_le_mul_of_nonneg_right (D.norm_Q0_le t) (norm_nonneg _))
    calc t * ‖D.Q0 t f‖ ≤ t * C := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
      _ < ε / 2 := by have := ht.2; rw [lt_div_iff₀ (by positivity : 0 < 2 * C)] at this; linarith
  rw [dist_eq_norm, show D.P1 t v - v = D.P1 t (v - u.apply) + (D.P1 t u.apply - u.apply) +
    (u.apply - v) by rw [map_sub]; abel]
  have hP := (ContinuousLinearMap.le_opNorm (D.P1 t) (v - u.apply)).trans
    (mul_le_mul_of_nonneg_right (D.norm_P1_le t) (norm_nonneg _))
  have hvy : ‖v - u.apply‖ < ε / (2 * (MP + 1)) := by simpa [dist_eq_norm] using hy_dist
  calc _ ≤ (‖D.P1 t (v - u.apply)‖ + ‖D.P1 t u.apply - u.apply‖) + ‖u.apply - v‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < (MP + 1) * (ε / (2 * (MP + 1))) + ε / 2 := by rw [norm_sub_rev u.apply v]; nlinarith
    _ = ε := by field_simp [show MP + 1 ≠ 0 by positivity]; ring

/-- Strong limit `P_t^1 v → 0` as `t → +∞` for all `v ∈ cl(R(T))`. -/
theorem tendsto_P1_atTop_of_mem_clRangeT {v : H₁} (hv : v ∈ D.clRangeT) :
    Tendsto (fun t : ℝ => D.P1 t v) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let MP := 1 + D.M / D.κ
  have hMP : 0 < MP := by have := D.hM_pos; have := D.hκ; positivity
  obtain ⟨_, ⟨⟨u0, hu0⟩, rfl⟩, hy_dist⟩ :=
    Metric.mem_closure_iff.mp hv (ε / (2 * MP)) (by positivity)
  let u : D.GraphDom := ⟨u0, hu0⟩; let C := (Real.sqrt D.κ)⁻¹ * ‖u.val‖ + 1
  filter_upwards [eventually_gt_atTop (max 0 (2 * C / ε))] with t ht
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hP1u : ‖D.P1 t u.apply‖ < ε / 2 := by
    rw [← D.T_P0Dom_eq_P1 ht_pos.ne' u,
      show (D.P0Dom t u.val).apply = t⁻¹ • D.Q0 t u.val by
        rw [D.Q0_apply ht_pos.ne' u.val, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul],
      norm_smul, norm_inv, Real.norm_of_nonneg ht_pos.le]
    have hQ := (ContinuousLinearMap.le_opNorm (D.Q0 t) u.val).trans
      (mul_le_mul_of_nonneg_right (D.norm_Q0_le t) (norm_nonneg _))
    have ht_big : 2 * C / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
    calc t⁻¹ * ‖D.Q0 t u.val‖ ≤ t⁻¹ * C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < ε / 2 := by
          rw [inv_mul_eq_div, div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
          rw [div_lt_iff₀ hε] at ht_big; linarith
  rw [dist_zero_right, show D.P1 t v = D.P1 t (v - u.apply) + D.P1 t u.apply by rw [map_sub]; abel]
  have hP := (ContinuousLinearMap.le_opNorm (D.P1 t) (v - u.apply)).trans
    (mul_le_mul_of_nonneg_right (D.norm_P1_le t) (norm_nonneg _))
  calc _ ≤ MP * ‖v - u.apply‖ + ‖D.P1 t u.apply‖ := (norm_add_le _ _).trans (add_le_add hP le_rfl)
    _ < MP * (ε / (2 * MP)) + ε / 2 := by
          have hd : ‖v - u.apply‖ < ε / (2 * MP) := by
            simpa [dist_eq_norm, u, GraphDom.apply] using hy_dist
          nlinarith
    _ = ε := by field_simp [hMP.ne']; ring

/-! ### Part 4: Balakrishnan operators, Frullani `(L₀^{-1/2})² = L₀⁻¹`, and FTC bridge -/

/-- Balakrishnan negative half-power `L₀^{-1/2} x = (2 / π) ∫₀^∞ P_t^0 x dt`. -/
def sqrtInv0 (x : H₀) : H₀ := (2 / Real.pi) • ∫ t in Ioi (0 : ℝ), D.P0 t x

/-- Balakrishnan positive half-power `√(L₀) x = (2 / π) ∫₀^∞ t⁻² (x - P_t^0 x) dt`. -/
def sqrtBal (x : H₀) : H₀ := (2 / Real.pi) • ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • (x - D.P0 t x)

/-- Decay estimate `‖P_t^0 (I - P_r^0)‖ ≤ (4 + 16 r²) / (1 + t²)` for `r, t > 0`. -/
theorem norm_P0_comp_one_sub_P0_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ‖(D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)‖ ≤ (4 + 16 * r ^ 2) / (1 + t ^ 2) := by
  have h2 : ‖(D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)‖ ≤ 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have hid : ‖ContinuousLinearMap.id ℂ H₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hsub : ‖ContinuousLinearMap.id ℂ H₀ - D.P0 r‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [D.norm_P0_le r])
      nlinarith [D.norm_P0_le t, norm_nonneg (ContinuousLinearMap.id ℂ H₀ - D.P0 r)])
  by_cases hcase : t ≤ 2 * r ∨ t ≤ 1
  · refine h2.trans ?_; rw [le_div_iff₀ (by positivity)]
    rcases hcase with h | h <;> nlinarith
  · push Not at hcase
    have hdiff : (D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r) =
        ((r ^ 2 / (r ^ 2 - t ^ 2) : ℝ) : ℂ) • (D.P0 t - D.P0 r) := by
      have hm := congrArg (fun T : H₀ →L[ℂ] H₀ => ((r ^ 2 / (r ^ 2 - t ^ 2) : ℝ) : ℂ) • T)
        (D.P0_sub_P0 t hr.ne')
      rw [smul_smul] at hm
      have hsc : ((r ^ 2 / (r ^ 2 - t ^ 2) : ℝ) : ℂ) * (((r ^ 2 - t ^ 2) / r ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
        have hd0 : r ^ 2 - t ^ 2 ≠ 0 := by nlinarith
        rw [show r ^ 2 / (r ^ 2 - t ^ 2) * ((r ^ 2 - t ^ 2) / r ^ 2) = 1 by field_simp [hr0, hd0]]
        exact Complex.ofReal_one
      rw [hsc, one_smul] at hm
      exact hm.symm
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hr 2), abs_of_neg (by nlinarith : r ^ 2 - t ^ 2 < 0)]
    have hsub2 : ‖D.P0 t - D.P0 r‖ ≤ 2 :=
      (norm_sub_le (D.P0 t) (D.P0 r)).trans (by linarith [D.norm_P0_le t, D.norm_P0_le r])
    refine (mul_le_mul_of_nonneg_left hsub2 (div_nonneg (sq_nonneg r) (by nlinarith))).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have hr1 : r ^ 2 < t ^ 2 / 4 := by nlinarith
    have ht1 : 1 < t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht1.le (sq_nonneg r)]

/-- Integrability of `t ↦ (1 + t²)⁻¹` on `(0, ∞)`. -/
theorem integrableOn_Ioi_inv_one_add_sq' :
    IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi 0) volume := by
  have hc : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun t => by
      change 1 + t ^ 2 ≠ 0; nlinarith [sq_nonneg t]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.pi / 2) 0
    (b := fun k : ℕ => (k + 1 : ℝ))
    (fun k => (hc.continuousOn.intervalIntegrable_of_Icc
      (show (0 : ℝ) ≤ (k + 1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])).1)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun k => by
      have hnon : ∀ t : ℝ, 0 ≤ (1 + t ^ 2)⁻¹ := fun t => by positivity
      rw [show (∫ t in (0 : ℝ)..(k + 1 : ℝ), ‖(1 + t ^ 2)⁻¹‖) =
        ∫ t in (0 : ℝ)..(k + 1 : ℝ), (1 + t ^ 2)⁻¹ from
        intervalIntegral.integral_congr fun t _ => Real.norm_of_nonneg (hnon t),
        integral_inv_one_add_sq]
      simp only [Real.arctan_zero, sub_zero]
      exact (Real.arctan_lt_pi_div_two (k + 1 : ℝ)).le)

/-- Integrability of `t ↦ P_t^0 ((I - P_r^0) x)` on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_P0_one_sub_P0 {r : ℝ} (hr : 0 < r) (x : H₀) :
    IntegrableOn (fun t : ℝ => D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)) (Ioi 0) :=
  (integrableOn_Ioi_inv_one_add_sq'.const_mul ((4 + 16 * r ^ 2) * ‖x‖)).mono'
    (((ContinuousLinearMap.apply ℂ H₀ _).continuous.comp_continuousOn
      D.P0_continuousOn).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have h := (ContinuousLinearMap.le_opNorm
        ((D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)) x).trans
        (mul_le_mul_of_nonneg_right (D.norm_P0_comp_one_sub_P0_le hr ht) (norm_nonneg x))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h)

/-- Integrability of the Balakrishnan integrand for `P_r^0 x` (`r > 0`). -/
theorem integrableOn_bal_P0 {r : ℝ} (hr : 0 < r) (x : H₀) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ • (D.P0 r x - D.P0 t (D.P0 r x))) (Ioi 0) :=
  IntegrableOn.congr_fun ((D.integrableOn_P0_one_sub_P0 hr x).smul (r ^ 2)⁻¹)
    (fun t ht => by
      have h := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comp_one_sub_P0_eq hr.ne' ht.ne')
      have hc := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comm r t)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.id_apply, map_sub] at h hc ⊢
      rw [hc] at h
      exact h.symm) measurableSet_Ioi

/-- Exact identity `sqrtBal D (P_r^0 x) = sqrtInv0 D (r⁻² (I - P_r^0) x)` for `r > 0`. -/
theorem sqrtBal_P0_eq_sqrtInv0 {r : ℝ} (hr : 0 < r) (x : H₀) :
    D.sqrtBal (D.P0 r x) =
      D.sqrtInv0 ((r ^ 2)⁻¹ • (ContinuousLinearMap.id ℂ H₀ - D.P0 r) x) := by
  simp only [sqrtBal, sqrtInv0]; congr 1
  calc ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • (D.P0 r x - D.P0 t (D.P0 r x))
      = ∫ t in Ioi (0 : ℝ), (r ^ 2)⁻¹ • D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht => by
            have h := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comp_one_sub_P0_eq hr.ne' ht.ne')
            have hc := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comm r t)
            simp only [smul_apply, ContinuousLinearMap.comp_apply,
              sub_apply, ContinuousLinearMap.id_apply, map_sub] at h hc ⊢
            rw [hc] at h
            exact h
    _ = ∫ t in Ioi (0 : ℝ), D.P0 t ((r ^ 2)⁻¹ • (ContinuousLinearMap.id ℂ H₀ - D.P0 r) x) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => by
            rw [rsmul_eq_csmul', rsmul_eq_csmul', map_smul]

end AKMData

end BotgeAnalysis2Lean.Frontiers
