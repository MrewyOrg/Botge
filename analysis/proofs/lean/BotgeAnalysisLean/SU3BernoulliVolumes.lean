/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3GenusHolonomy
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries

/-!
# Triple-Bernoulli Parseval Master Lemma, Witten Zetas, and Symplectic Moduli Volumes

Proves:
1. The unified triple-Bernoulli Parseval master lemma `integral_triple_periodizedBernoulli`
   for all `k ≥ 2` and arbitrary real shifts `u₁, u₂ : ℝ`, plus the reusable 6-chamber
   decomposition `tsum_int_pair_eq_six_chambers` matching `irrepDim` and `irrepTriality`.
2. Twisted `SU(3)` Witten zeta functions `su3WittenZeta m (2g - 2)` (`g ≥ 2`), specialized from
   even `k = 2g - 2` at `(u₁, u₂) = (m/3, 2m/3)`, with exact closed forms for `g ∈ {2, 3, 4}`
   and `m ∈ {0, 1, 2}`.
3. Rational Atiyah–Bott–Goldman symplectic volumes at `g = 2`: `1/20160` (singular untwisted
   `M_2^(0)(SU(3))`), `53/1632960` (smooth compact `M_2^(1)(SU(3))`), and `53/132269760`
   (compact orbifold `M_2^(1)(PSU(3))`).
4. Topological limit `lim_{t → 0⁺} Z_{Σ_g}^{(m)}(t) = ζ_{SU(3)}^{(m)}(2g - 2)`, universal
   twisting inequality `ζ^(1,2)(2g - 2) < 1 < ζ^(0)(2g - 2)`, and large-genus asymptotics
   `1 + 2 · 3^{-(2g-2)} cos(2πm/3) + O(6^{-(2g-2)})`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter MeasureTheory Topology

open scoped Nat

/-! ### Unified Triple-Bernoulli Parseval Master Lemma and 6-Chamber Decomposition -/

/-- The `n`-th Fourier coefficient of `periodizedBernoulli k` on `UnitAddCircle`. -/
noncomputable def bernoulliFC (k : ℕ) (n : ℤ) : ℂ :=
  -(k ! : ℂ) / (2 * Real.pi * Complex.I * (n : ℂ)) ^ k

theorem summable_norm_bernoulliFC {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℤ => ‖bernoulliFC k n‖) := by
  have hrew : ∀ n : ℤ,
      ‖bernoulliFC k n‖ = ((k ! : ℝ) / (2 * Real.pi) ^ k) * |1 / (n : ℝ) ^ k| := by
    intro n
    unfold bernoulliFC
    rw [norm_div, norm_neg, Complex.norm_natCast, norm_pow, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, one_div, abs_inv, abs_pow,
      div_mul_eq_mul_div]
    ring
  simp_rw [hrew]
  refine Summable.mul_left _ ?_
  rwa [summable_abs_iff, Real.summable_one_div_int_pow]

theorem periodizedBernoulli_coe_eq_fract (k : ℕ) (x : ℝ) :
    periodizedBernoulli k (x : UnitAddCircle) = bernoulliFun k (Int.fract x) := by
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    exact (Int.self_sub_fract x).symm
  rw [hcoe, periodizedBernoulli,
    AddCircle.liftIco_coe_apply (show Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) by
      rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)]

theorem periodizedBernoulli_coe_add_int (k : ℕ) (x : ℝ) (n : ℤ) :
    periodizedBernoulli k (((x + (n : ℝ) : ℝ) : UnitAddCircle)) =
      periodizedBernoulli k (x : UnitAddCircle) := by
  rw [periodizedBernoulli_coe_eq_fract, periodizedBernoulli_coe_eq_fract, Int.fract_add_intCast]

theorem periodizedBernoulli_hasSum_fourier {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasSum (fun n : ℤ => bernoulliFC k n * fourier n (x : UnitAddCircle))
      (periodizedBernoulli k (x : UnitAddCircle) : ℂ) := by
  have hfract : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ico_subset_Icc_self ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    exact (Int.self_sub_fract x).symm
  have hbase := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk hfract).mul_left
    (-(k ! : ℂ) / (2 * Real.pi * Complex.I) ^ k)
  have hfac : -(k ! : ℂ) / (2 * Real.pi * Complex.I) ^ k *
      (-(2 * Real.pi * Complex.I) ^ k / (k ! : ℂ) * (bernoulliFun k (Int.fract x) : ℂ)) =
      (periodizedBernoulli k (x : UnitAddCircle) : ℂ) := by
    rw [periodizedBernoulli_coe_eq_fract]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 :=
      pow_ne_zero k (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    have hfact : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [h2pi, hfact]
  rw [hfac] at hbase
  refine hbase.congr_fun fun n => ?_
  rw [hcoe]
  unfold bernoulliFC
  rw [mul_pow, ← div_div]
  ring

theorem fourier_coe_add (n : ℤ) (x u : ℝ) :
    fourier n (((x + u : ℝ) : UnitAddCircle)) =
      fourier n (x : UnitAddCircle) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ)) := by
  simp only [fourier_coe_apply, ofReal_one, div_one, ofReal_add]
  rw [← Complex.exp_add]
  congr 1; ring

theorem integral_fourier_zero_one (m : ℤ) :
    ∫ x in (0 : ℝ)..1, fourier m (x : UnitAddCircle) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hrew : (fun x : ℝ => fourier m (x : UnitAddCircle)) =
        fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) := by
      funext x; simp only [fourier_coe_apply, ofReal_one, div_one]
    rw [hrew]
    have hc : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ =>
        Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) /
          (2 * Real.pi * Complex.I * (m : ℂ)))
      (f' := fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)))
      (fun x _ => by
        have hd1 : HasDerivAt (fun x : ℝ =>
            (2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))
            (2 * Real.pi * Complex.I * (m : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
            (2 * Real.pi * Complex.I * (m : ℂ))
        have hd2 := hd1.cexp.div_const (2 * Real.pi * Complex.I * (m : ℂ))
        convert hd2 using 1
        field_simp [hc])
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        |>.intervalIntegrable _ _)]
    simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1, sub_self]

/-- Unified triple-Bernoulli Parseval master lemma for all `k ≥ 2` and real shifts `u₁, u₂`. -/
theorem integral_triple_periodizedBernoulli {k : ℕ} (hk : 2 ≤ k) (u₁ u₂ : ℝ) :
    ((∫ x in (0 : ℝ)..1,
        periodizedBernoulli k (x : UnitAddCircle) *
          periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
          periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) =
      -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
        ∑' n : ℤ × ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂)) /
            ((-(n.1 + n.2) * n.1 * n.2 : ℤ) : ℂ) ^ k := by
  let g : ℝ → ℤ × (ℤ × ℤ) → ℂ := fun x p =>
    (bernoulliFC k p.1 * fourier p.1 (x : UnitAddCircle)) *
      ((bernoulliFC k p.2.1 * fourier p.2.1 (((x + u₁ : ℝ) : UnitAddCircle))) *
        (bernoulliFC k p.2.2 * fourier p.2.2 (((x + u₂ : ℝ) : UnitAddCircle))))
  have hnorm_sum : Summable (fun n : ℤ => ‖bernoulliFC k n‖) := summable_norm_bernoulliFC hk
  have hdom2 : Summable (fun q : ℤ × ℤ => ‖bernoulliFC k q.1‖ * ‖bernoulliFC k q.2‖) :=
    hnorm_sum.mul_of_nonneg hnorm_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hdom3 : Summable (fun p : ℤ × (ℤ × ℤ) =>
      ‖bernoulliFC k p.1‖ * (‖bernoulliFC k p.2.1‖ * ‖bernoulliFC k p.2.2‖)) :=
    hnorm_sum.mul_of_nonneg hdom2 (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hfour_norm : ∀ (n : ℤ) (y : ℝ), ‖fourier n (y : UnitAddCircle)‖ = 1 := fun n y => by
    simp only [fourier_coe_apply, ofReal_one, div_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (y : ℂ) =
        ((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hpt : ∀ x : ℝ,
      ((periodizedBernoulli k (x : UnitAddCircle) *
          periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
          periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) =
        ∑' p : ℤ × (ℤ × ℤ), g x p := fun x => by
    have h0 := periodizedBernoulli_hasSum_fourier hk x
    have h1 := periodizedBernoulli_hasSum_fourier hk (x + u₁)
    have h2 := periodizedBernoulli_hasSum_fourier hk (x + u₂)
    have hs0 : Summable (fun n : ℤ => ‖bernoulliFC k n * fourier n (x : UnitAddCircle)‖) :=
      hnorm_sum.congr fun n => by rw [norm_mul, hfour_norm, mul_one]
    have hs1 : Summable (fun n : ℤ =>
        ‖bernoulliFC k n * fourier n (((x + u₁ : ℝ) : UnitAddCircle))‖) :=
      hnorm_sum.congr fun n => by rw [norm_mul, hfour_norm, mul_one]
    have hs2 : Summable (fun n : ℤ =>
        ‖bernoulliFC k n * fourier n (((x + u₂ : ℝ) : UnitAddCircle))‖) :=
      hnorm_sum.congr fun n => by rw [norm_mul, hfour_norm, mul_one]
    have hs12 : Summable (fun q : ℤ × ℤ =>
        ‖(bernoulliFC k q.1 * fourier q.1 (((x + u₁ : ℝ) : UnitAddCircle))) *
          (bernoulliFC k q.2 * fourier q.2 (((x + u₂ : ℝ) : UnitAddCircle)))‖) :=
      hdom2.congr fun q => by rw [norm_mul, norm_mul, norm_mul, hfour_norm, hfour_norm]; ring
    have h12 : (periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) : ℂ) *
        (periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℂ) =
        ∑' q : ℤ × ℤ,
          (bernoulliFC k q.1 * fourier q.1 (((x + u₁ : ℝ) : UnitAddCircle))) *
            (bernoulliFC k q.2 * fourier q.2 (((x + u₂ : ℝ) : UnitAddCircle))) := by
      rw [← h1.tsum_eq, ← h2.tsum_eq]
      exact tsum_mul_tsum_of_summable_norm hs1 hs2
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← h0.tsum_eq, h12]
    exact tsum_mul_tsum_of_summable_norm hs0 hs12
  have hcont_p : Continuous (fun x : ℝ =>
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle))) := by
    have hc := periodizedBernoulli.continuous (k := k) (by omega)
    exact ((hc.comp continuous_quot_mk).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))
  rw [show ((∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1, ((periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) from
    (Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_p.intervalIntegrable _ _)).symm]
  simp_rw [hpt, intervalIntegral.integral_of_le zero_le_one]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ_univ : μ Set.univ = 1 := by simp [μ]
  rw [integral_tsum (fun p => by
    have hf_cont : ∀ y : ℝ → ℝ, Continuous y →
        ∀ n : ℤ, Continuous (fun x : ℝ => fourier n ((y x : ℝ) : UnitAddCircle)) :=
      fun y hy n => (fourier n).continuous.comp (continuous_quot_mk.comp hy)
    exact ((continuous_const.mul (hf_cont _ continuous_id p.1)).mul
      ((continuous_const.mul (hf_cont _ (continuous_id.add continuous_const) p.2.1)).mul
        (continuous_const.mul (hf_cont _ (continuous_id.add continuous_const) p.2.2))))
      |>.aestronglyMeasurable)]
  · have hfc_prod : ∀ q : ℤ × ℤ,
        bernoulliFC k (-(q.1 + q.2)) * bernoulliFC k q.1 * bernoulliFC k q.2 =
          -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) /
            ((-(q.1 + q.2) * q.1 * q.2 : ℤ) : ℂ) ^ k := fun q => by
      unfold bernoulliFC
      rw [show 3 * k = k + k + k by ring, pow_add, pow_add]
      push_cast
      have hpow :
          (2 * (Real.pi : ℂ) * Complex.I * -(↑q.1 + ↑q.2)) ^ k *
            (2 * (Real.pi : ℂ) * Complex.I * ↑q.1) ^ k *
            (2 * (Real.pi : ℂ) * Complex.I * ↑q.2) ^ k =
          (2 * (Real.pi : ℂ) * Complex.I) ^ k * (2 * (Real.pi : ℂ) * Complex.I) ^ k *
            (2 * (Real.pi : ℂ) * Complex.I) ^ k * (-(↑q.1 + ↑q.2) * ↑q.1 * ↑q.2) ^ k := by
        rw [show (-(↑q.1 + ↑q.2) * ↑q.1 * ↑q.2 : ℂ) ^ k =
            (-(↑q.1 + ↑q.2)) ^ k * (↑q.1 : ℂ) ^ k * (↑q.2 : ℂ) ^ k by rw [mul_pow, mul_pow],
          mul_pow (2 * (Real.pi : ℂ) * Complex.I),
          mul_pow (2 * (Real.pi : ℂ) * Complex.I),
          mul_pow (2 * (Real.pi : ℂ) * Complex.I)]
        ring
      have hnum : -(k ! : ℂ) * -(k ! : ℂ) * -(k ! : ℂ) = -((k ! : ℂ) ^ 3) := by ring
      rw [div_mul_div_comm, div_mul_div_comm, hnum, hpow, div_div]
    have hint_term : ∀ p : ℤ × (ℤ × ℤ),
        (∫ x, g x p ∂μ) =
          if p.1 = -(p.2.1 + p.2.2) then
            -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
              (Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂)) /
                ((-(p.2.1 + p.2.2) * p.2.1 * p.2.2 : ℤ) : ℂ) ^ k)
          else 0 := fun p => by
      have hrew : (fun x : ℝ => g x p) = fun x : ℝ =>
          (bernoulliFC k p.1 * bernoulliFC k p.2.1 * bernoulliFC k p.2.2 *
            Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂))) *
          fourier (p.1 + p.2.1 + p.2.2) (x : UnitAddCircle) := by
        funext x; dsimp only [g]
        rw [fourier_coe_add p.2.1 x u₁, fourier_coe_add p.2.2 x u₂]
        have hfadd : fourier p.1 (x : UnitAddCircle) * fourier p.2.1 (x : UnitAddCircle) *
            fourier p.2.2 (x : UnitAddCircle) =
            fourier (p.1 + p.2.1 + p.2.2) (x : UnitAddCircle) := by
          simp only [fourier_coe_apply, ofReal_one, div_one, ← Complex.exp_add]
          congr 1; push_cast; ring
        have headd :
            Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ) * (u₁ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (p.2.2 : ℂ) * (u₂ : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc _ = (bernoulliFC k p.1 * bernoulliFC k p.2.1 * bernoulliFC k p.2.2 *
              (Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ) * (u₁ : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (p.2.2 : ℂ) * (u₂ : ℂ)))) *
              (fourier p.1 (x : UnitAddCircle) * fourier p.2.1 (x : UnitAddCircle) *
                fourier p.2.2 (x : UnitAddCircle)) := by ring
          _ = _ := by rw [headd, hfadd]
      rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_fourier_zero_one]
      have hiff : p.1 + p.2.1 + p.2.2 = 0 ↔ p.1 = -(p.2.1 + p.2.2) := by omega
      simp only [hiff]
      split_ifs with hp
      · rw [hp, mul_one, hfc_prod p.2]; ring
      · rw [mul_zero]
    rw [tsum_congr hint_term]
    let d : ℤ × (ℤ × ℤ) → ℂ := fun p =>
      if p.1 = -(p.2.1 + p.2.2) then
        -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
          (Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂)) /
            ((-(p.2.1 + p.2.2) * p.2.1 * p.2.2 : ℤ) : ℂ) ^ k)
      else 0
    have hdiag : Summable d := by
      refine Summable.of_norm_bounded hdom3 fun p => ?_
      dsimp only [d]
      split_ifs with hp
      · have hne : ‖Complex.exp (2 * Real.pi * Complex.I *
            ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂))‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂) =
              ((2 * Real.pi * ((p.2.1 : ℝ) * u₁ + (p.2.2 : ℝ) * u₂) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hp, show -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
            (Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂)) /
              ((-(p.2.1 + p.2.2) * p.2.1 * p.2.2 : ℤ) : ℂ) ^ k) =
            bernoulliFC k (-(p.2.1 + p.2.2)) * bernoulliFC k p.2.1 * bernoulliFC k p.2.2 *
              Complex.exp (2 * Real.pi * Complex.I * ((p.2.1 : ℂ) * u₁ + (p.2.2 : ℂ) * u₂)) by
            rw [hfc_prod p.2]; ring,
          norm_mul, norm_mul, norm_mul, hne, mul_one, mul_assoc]
      · simp only [norm_zero]; positivity
    let e : (ℤ × ℤ) × ℤ ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun ⟨q, n₁⟩ => (n₁, q)
        invFun := fun ⟨n₁, q⟩ => (q, n₁)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreidx : ∑' p : ℤ × (ℤ × ℤ), d p = ∑' c : (ℤ × ℤ) × ℤ, (d ∘ e) c :=
      (e.tsum_eq d).symm
    change ∑' p : ℤ × (ℤ × ℤ), d p = _
    rw [hreidx, (hdiag.comp_injective e.injective).tsum_prod' fun q =>
      summable_of_ne_finset_zero (s := {-(q.1 + q.2)}) fun n₁ hn₁ => by
        change d (n₁, q) = 0
        dsimp only [d]
        rw [ite_eq_right_iff]
        intro h
        exact absurd h (Finset.notMem_singleton.mp hn₁)]
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [tsum_eq_single (-(q.1 + q.2)) fun n₁ hn₁ => by
      change d (n₁, q) = 0
      dsimp only [d]
      exact ite_eq_right hn₁]
    change d (-(q.1 + q.2), q) = _
    dsimp only [d]
    simp only [↓reduceIte]
  · refine ne_of_lt ?_
    have hbd : ∀ p : ℤ × (ℤ × ℤ),
        ∫⁻ x, ‖g x p‖ₑ ∂μ ≤
          ENNReal.ofReal (‖bernoulliFC k p.1‖ *
            (‖bernoulliFC k p.2.1‖ * ‖bernoulliFC k p.2.2‖)) := fun p => by
      calc _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (‖bernoulliFC k p.1‖ *
              (‖bernoulliFC k p.2.1‖ * ‖bernoulliFC k p.2.2‖)) ∂μ :=
            lintegral_mono fun x => by
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [g]
              simp only [norm_mul, hfour_norm, mul_one, le_refl]
        _ = _ := by simp [lintegral_const, hμ_univ]
    calc _ ≤ ∑' p : ℤ × (ℤ × ℤ), ENNReal.ofReal (‖bernoulliFC k p.1‖ *
              (‖bernoulliFC k p.2.1‖ * ‖bernoulliFC k p.2.2‖)) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' p : ℤ × (ℤ × ℤ),
            ‖bernoulliFC k p.1‖ * (‖bernoulliFC k p.2.1‖ * ‖bernoulliFC k p.2.2‖)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hdom3).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Six-chamber embedding of `Fin 6 × (ℕ × ℕ)` onto `{(n₂, n₃) ∈ ℤ² | n₂ ≠ 0 ∧ n₃ ≠ 0 ∧ n₂+n₃ ≠ 0}`
matching the six Weyl-permutation terms of `altPoly (p + q + 2) (q + 1) 0`. -/
def su3ChamberEmb : Fin 6 × (ℕ × ℕ) → ℤ × ℤ
  | (0, (p, q)) => ((p + 1 : ℤ), (q + 1 : ℤ))
  | (1, (p, q)) => (-(p + q + 2 : ℤ), (p + 1 : ℤ))
  | (2, (p, q)) => ((q + 1 : ℤ), -(p + q + 2 : ℤ))
  | (3, (p, q)) => (-(q + 1 : ℤ), -(p + 1 : ℤ))
  | (4, (p, q)) => ((p + q + 2 : ℤ), -(q + 1 : ℤ))
  | (5, (p, q)) => (-(p + 1 : ℤ), (p + q + 2 : ℤ))

theorem su3ChamberEmb_injective : Function.Injective su3ChamberEmb := by
  rintro ⟨i₁, ⟨p₁, q₁⟩⟩ ⟨i₂, ⟨p₂, q₂⟩⟩ h
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [su3ChamberEmb, Prod.mk.injEq] at h ⊢
  all_goals first | omega | (exact ⟨trivial, by omega, by omega⟩)

theorem su3ChamberEmb_surj_nonzero {n : ℤ × ℤ} (h1 : n.1 ≠ 0) (h2 : n.2 ≠ 0)
    (h12 : n.1 + n.2 ≠ 0) : ∃ x : Fin 6 × (ℕ × ℕ), su3ChamberEmb x = n := by
  rcases n with ⟨a, b⟩
  dsimp only at h1 h2 h12
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hab : 0 < a + b
  · exact ⟨(0, ((a - 1).toNat, (b - 1).toNat)), by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩
  · omega
  · exact ⟨(4, ((a + b - 1).toNat, (-b - 1).toNat)),
      by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩
  · exact ⟨(2, ((-a - b - 1).toNat, (a - 1).toNat)),
      by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩
  · exact ⟨(5, ((-a - 1).toNat, (a + b - 1).toNat)),
      by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩
  · exact ⟨(1, ((b - 1).toNat, (-a - b - 1).toNat)),
      by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩
  · omega
  · exact ⟨(3, ((-b - 1).toNat, (-a - 1).toNat)),
      by simp only [su3ChamberEmb, Prod.mk.injEq]; omega⟩

theorem su3ChamberEmb_prod (i : Fin 6) (p q : ℕ) :
    (-((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2)) *
        (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 =
      (if i.val < 3 then (-2 : ℤ) else (2 : ℤ)) * (irrepDim p q : ℤ) := by
  have hd : 2 * (irrepDim p q : ℤ) = ((p : ℤ) + 1) * ((q : ℤ) + 1) * ((p : ℤ) + (q : ℤ) + 2) := by
    exact_mod_cast two_mul_irrepDim p q
  fin_cases i <;>
    simp only [su3ChamberEmb, (by decide : (0 : ℕ) < 3),
      (by decide : (1 : ℕ) < 3), (by decide : (2 : ℕ) < 3), (by decide : ¬ (3 : ℕ) < 3),
      (by decide : ¬ (4 : ℕ) < 3), (by decide : ¬ (5 : ℕ) < 3), ↓reduceIte] <;>
    linarith [hd]

private theorem su3ChamberEmb_nonzero (x : Fin 6 × (ℕ × ℕ)) :
    (su3ChamberEmb x).1 ≠ 0 ∧ (su3ChamberEmb x).2 ≠ 0 ∧
      (su3ChamberEmb x).1 + (su3ChamberEmb x).2 ≠ 0 := by
  rcases x with ⟨i, ⟨p, q⟩⟩
  fin_cases i <;> simp only [su3ChamberEmb] <;> omega

private theorem exists_su3ChamberSupportEquiv {f : ℤ × ℤ → ℂ}
    (h0 : ∀ n : ℤ × ℤ, n.1 = 0 ∨ n.2 = 0 ∨ n.1 + n.2 = 0 → f n = 0) :
    ∃ e : Function.support (fun x : Fin 6 × (ℕ × ℕ) => f (su3ChamberEmb x)) ≃
      Function.support f, ∀ x, (e x).1 = su3ChamberEmb x.1 := by
  have hnz : ∀ n : Function.support f,
      n.1.1 ≠ 0 ∧ n.1.2 ≠ 0 ∧ n.1.1 + n.1.2 ≠ 0 := fun n =>
    ⟨fun h => n.2 (h0 n.1 (Or.inl h)), fun h => n.2 (h0 n.1 (Or.inr (Or.inl h))),
      fun h => n.2 (h0 n.1 (Or.inr (Or.inr h)))⟩
  refine ⟨{ toFun := fun x => ⟨su3ChamberEmb x.1, x.2⟩
            invFun := fun n =>
              let h := hnz n
              ⟨Classical.choose (su3ChamberEmb_surj_nonzero h.1 h.2.1 h.2.2), by
                have hx := Classical.choose_spec (su3ChamberEmb_surj_nonzero h.1 h.2.1 h.2.2)
                rw [Function.mem_support, hx]; exact n.2⟩
            left_inv := fun x => Subtype.ext <| su3ChamberEmb_injective <| by
              have h := su3ChamberEmb_nonzero x.1
              exact Classical.choose_spec (su3ChamberEmb_surj_nonzero h.1 h.2.1 h.2.2)
            right_inv := fun n => Subtype.ext <| by
              have h := hnz n
              exact Classical.choose_spec (su3ChamberEmb_surj_nonzero h.1 h.2.1 h.2.2) },
    fun _ => rfl⟩

/-- Reusable 6-chamber decomposition of any summable function on `ℤ × ℤ` vanishing on the three
coordinate/diagonal walls `n₁ = 0`, `n₂ = 0`, and `n₁ + n₂ = 0`. -/
theorem tsum_int_pair_eq_six_chambers {f : ℤ × ℤ → ℂ} (hf : Summable f)
    (h0 : ∀ n : ℤ × ℤ, n.1 = 0 ∨ n.2 = 0 ∨ n.1 + n.2 = 0 → f n = 0) :
    ∑' n : ℤ × ℤ, f n = ∑' r : ℕ × ℕ, ∑ i : Fin 6, f (su3ChamberEmb (i, r)) := by
  let g : Fin 6 × (ℕ × ℕ) → ℂ := fun x => f (su3ChamberEmb x)
  have hcomp_sum : Summable g := hf.comp_injective su3ChamberEmb_injective
  obtain ⟨eSub, heSub⟩ := exists_su3ChamberSupportEquiv h0
  have heq : ∑' x : Fin 6 × (ℕ × ℕ), g x = ∑' n : ℤ × ℤ, f n := by
    calc ∑' x : Fin 6 × (ℕ × ℕ), g x
        = ∑' x : Function.support g, g x.1 := by
          symm
          exact (tsum_subtype (Function.support g) g).trans (by rw [Set.indicator_support])
      _ = ∑' x : Function.support g, f (eSub x).1 :=
          tsum_congr fun x => by dsimp only [g]; rw [heSub x]
      _ = ∑' n : Function.support f, f n.1 :=
          eSub.tsum_eq (fun n : Function.support f => f n.1)
      _ = ∑' n : ℤ × ℤ, f n := by
          rw [tsum_subtype, Set.indicator_support]
  rw [← heq]
  have hswap := ((Equiv.prodComm (ℕ × ℕ) (Fin 6)).tsum_eq g).symm
  have hps := (hcomp_sum.comp_injective (Equiv.prodComm (ℕ × ℕ) (Fin 6)).injective).tsum_prod'
    (fun _ => (hasSum_fintype _).summable)
  rw [hswap]
  exact hps.trans (tsum_congr fun r => tsum_fintype _)

theorem summable_inv_irrepDim_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun r : ℕ × ℕ => ((irrepDim r.1 r.2 : ℝ) ^ s)⁻¹) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => by
    have hd_ge1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hd_ge1 hs)) summable_inv_irrepDim_sq

theorem summable_triple_bernoulli_rhs {k : ℕ} (hk : 2 ≤ k) (u₁ u₂ : ℝ) :
    Summable (fun n : ℤ × ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂)) /
        ((-(n.1 + n.2) * n.1 * n.2 : ℤ) : ℂ) ^ k) := by
  let g : ℤ → ℝ := fun m => |1 / (m : ℝ) ^ k|
  have hg : Summable g := by
    dsimp only [g]
    rwa [summable_abs_iff, Real.summable_one_div_int_pow]
  have hdom : Summable (fun n : ℤ × ℤ => g n.1 * g n.2) :=
    hg.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases h0 : n.1 = 0 ∨ n.2 = 0 ∨ n.1 + n.2 = 0
  · have hz : (-(n.1 + n.2) * n.1 * n.2 : ℤ) = 0 := by rcases h0 with h | h | h <;> simp [h]
    rw [hz, Int.cast_zero, zero_pow (by omega), div_zero, norm_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · push Not at h0
    rcases h0 with ⟨h1, h2, h12⟩
    have hne : ‖Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂) =
          ((2 * Real.pi * ((n.1 : ℝ) * u₁ + (n.2 : ℝ) * u₂) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h12_ge : (1 : ℝ) ≤ |((n.1 + n.2 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs h12
    have h1_pos : (0 : ℝ) < |(n.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h1)
    have h2_pos : (0 : ℝ) < |(n.2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h2)
    have hprod_eq : |((-(n.1 + n.2) * n.1 * n.2 : ℤ) : ℝ)| =
        |((n.1 + n.2 : ℤ) : ℝ)| * |(n.1 : ℝ)| * |(n.2 : ℝ)| := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_neg, abs_mul, abs_mul, abs_neg]
    have hle : |(n.1 : ℝ)| ^ k * |(n.2 : ℝ)| ^ k ≤
        |((-(n.1 + n.2) * n.1 * n.2 : ℤ) : ℝ)| ^ k := by
      rw [hprod_eq, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg h1_pos.le h2_pos.le) ?_ k
      nlinarith [mul_pos h1_pos h2_pos]
    rw [norm_div, hne, norm_pow, Complex.norm_intCast, one_div]
    dsimp only [g]
    rw [one_div, one_div, abs_inv, abs_inv, abs_pow, abs_pow, ← mul_inv]
    exact inv_anti₀ (mul_pos (pow_pos h1_pos k) (pow_pos h2_pos k)) hle

/-! ### Twisted `SU(3)` Witten Zeta Functions -/

/-- Complex twisted `SU(3)` Witten zeta series `∑_{p,q ≥ 0} ζ^{m·tri(p,q)} d_{p,q}^{-s}`. -/
noncomputable def su3WittenZetaC (m s : ℕ) : ℂ :=
  ∑' r : ℕ × ℕ, su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s

/-- Real twisted `SU(3)` Witten zeta function `ζ_{SU(3)}^{(m)}(s)` (`s ≥ 2`). -/
noncomputable def su3WittenZeta (m s : ℕ) : ℝ :=
  (su3WittenZetaC m s).re

theorem norm_su3Zeta_pow (k : ℕ) : ‖su3Zeta ^ k‖ = 1 := by
  rw [norm_pow]; unfold su3Zeta
  rw [show 2 * (Real.pi : ℂ) / 3 * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem summable_su3WittenZetaC (m : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun r : ℕ × ℕ =>
      su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s) :=
  Summable.of_norm_bounded (summable_inv_irrepDim_pow hs) fun r => by
    rw [norm_div, norm_su3Zeta_pow, norm_pow, Complex.norm_natCast, one_div]

theorem su3WittenZetaC_im_eq_zero (m s : ℕ) : (su3WittenZetaC m s).im = 0 := by
  let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
  have hconj : star (su3WittenZetaC m s) = su3WittenZetaC m s := by
    rw [su3WittenZetaC, Complex.star_def, Complex.conj_tsum]
    calc ∑' r : ℕ × ℕ, starRingEnd ℂ
            (su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s)
        = ∑' r : ℕ × ℕ,
            su3Zeta ^ (m * irrepTriality r.2 r.1) / (irrepDim r.2 r.1 : ℂ) ^ s := by
          refine tsum_congr fun r => ?_
          rw [map_div₀, map_pow, map_pow, Complex.conj_natCast, irrepDim_symm r.2 r.1]
          congr 1
          have h1 : starRingEnd ℂ su3Zeta = su3Zeta ^ 2 := by
            unfold su3Zeta
            rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
            have hd : Complex.exp (starRingEnd ℂ (2 * Real.pi / 3 * Complex.I)) /
                Complex.exp ((2 : ℂ) * (2 * Real.pi / 3 * Complex.I)) = 1 := by
              rw [← Complex.exp_sub]
              have harg : starRingEnd ℂ (2 * (Real.pi : ℂ) / 3 * Complex.I) -
                  (2 : ℂ) * (2 * Real.pi / 3 * Complex.I) = -(2 * Real.pi * Complex.I) := by
                simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat,
                  Complex.conj_I]; ring
              rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
            exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hd
          rw [h1, ← pow_mul, su3Zeta_pow_mod_three (2 * (m * irrepTriality r.1 r.2)),
            su3Zeta_pow_mod_three (m * irrepTriality r.2 r.1)]
          congr 1
          have htri : (2 * irrepTriality r.1 r.2) % 3 = irrepTriality r.2 r.1 := by
            unfold irrepTriality; omega
          rw [show 2 * (m * irrepTriality r.1 r.2) = m * (2 * irrepTriality r.1 r.2) by ring,
            Nat.mul_mod, htri, Nat.mod_mul_mod]
      _ = _ := e.tsum_eq (fun r : ℕ × ℕ =>
          su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s)
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem su3WittenZeta_ofReal_eq (m s : ℕ) :
    (su3WittenZeta m s : ℂ) = su3WittenZetaC m s :=
  Complex.ext rfl (su3WittenZetaC_im_eq_zero m s).symm

theorem su3WittenZeta_eq_tsum_cos (m : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    su3WittenZeta m s =
      ∑' r : ℕ × ℕ,
        Real.cos (2 * Real.pi * ((m * irrepTriality r.1 r.2 : ℕ) : ℝ) / 3) /
          (irrepDim r.1 r.2 : ℝ) ^ s := by
  have hsum := Complex.reCLM.hasSum (summable_su3WittenZetaC m hs).hasSum
  have heq : su3WittenZeta m s =
      ∑' r : ℕ × ℕ,
        (su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s).re :=
    hsum.tsum_eq.symm
  rw [heq]
  refine tsum_congr fun r => ?_
  have hpow : su3Zeta ^ (m * irrepTriality r.1 r.2) =
      Complex.exp (((2 * Real.pi * ((m * irrepTriality r.1 r.2 : ℕ) : ℝ) / 3 : ℝ) : ℂ) *
        Complex.I) := by
    unfold su3Zeta; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hden : ((irrepDim r.1 r.2 : ℂ) ^ s) = (((irrepDim r.1 r.2 : ℝ) ^ s : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpow, hden, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

theorem su3WittenZeta_mod_three (m s : ℕ) :
    su3WittenZeta (m % 3) s = su3WittenZeta m s := by
  unfold su3WittenZeta su3WittenZetaC
  congr 1; refine tsum_congr fun r => ?_
  congr 1
  rw [su3Zeta_pow_mod_three ((m % 3) * irrepTriality r.1 r.2),
    su3Zeta_pow_mod_three (m * irrepTriality r.1 r.2), Nat.mod_mul_mod]

theorem su3WittenZeta_two_eq_one (s : ℕ) :
    su3WittenZeta 2 s = su3WittenZeta 1 s := by
  let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
  have hc : su3WittenZetaC 2 s = su3WittenZetaC 1 s := by
    unfold su3WittenZetaC
    rw [← e.tsum_eq (fun r : ℕ × ℕ =>
      su3Zeta ^ (1 * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ s)]
    refine tsum_congr fun r => ?_
    dsimp [e]
    rw [irrepDim_symm r.2 r.1]
    congr 1
    rw [su3Zeta_pow_mod_three (2 * irrepTriality r.1 r.2),
      su3Zeta_pow_mod_three (1 * irrepTriality r.2 r.1)]
    congr 1; unfold irrepTriality; omega
  exact congrArg Complex.re hc

private theorem exp_z3_eq_zeta_pow (m : ℕ) (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 3 * (m : ℂ)) =
      su3Zeta ^ (m * (n % 3).toNat) := by
  have hmod : n = 3 * (n / 3) + n % 3 := by omega
  have hnn : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
  have hcast : ((n % 3).toNat : ℤ) = n % 3 := Int.toNat_of_nonneg hnn
  have hdiv : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 3 * (m : ℂ)) /
      Complex.exp (2 * Real.pi * Complex.I / 3 * ((m * (n % 3).toNat : ℕ) : ℂ)) = 1 := by
    rw [← Complex.exp_sub]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / 3 * (m : ℂ) -
        2 * Real.pi * Complex.I / 3 * ((m * (n % 3).toNat : ℕ) : ℂ) =
        ((m * (n / 3) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn : (n : ℂ) = 3 * ((n / 3 : ℤ) : ℂ) + ((n % 3).toNat : ℂ) := by
        rw [← Int.cast_natCast, hcast]; exact_mod_cast hmod
      rw [hn]; push_cast; ring
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I _
  have h1 := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv
  rw [h1]; unfold su3Zeta; rw [← Complex.exp_nat_mul]; congr 1; ring

/-- Even-`k = 2g - 2` triple-Bernoulli representation of `su3WittenZeta m (2g - 2)` (`g ≥ 2`). -/
theorem su3WittenZeta_eq_bernoulli {g : ℕ} (hg : 2 ≤ g) (m : ℕ) :
    su3WittenZeta m (2 * g - 2) =
      (-1 : ℝ) ^ g * 2 ^ (2 * g - 2) * (2 * Real.pi) ^ (6 * g - 6) /
          (6 * (((2 * g - 2)! : ℝ) ^ 3)) *
        ∫ x in (0 : ℝ)..1,
          periodizedBernoulli (2 * g - 2) (x : UnitAddCircle) *
            periodizedBernoulli (2 * g - 2) (((x + (m : ℝ) / 3 : ℝ) : UnitAddCircle)) *
            periodizedBernoulli (2 * g - 2) (((x + 2 * (m : ℝ) / 3 : ℝ) : UnitAddCircle)) := by
  let k : ℕ := 2 * g - 2
  have hk : 2 ≤ k := by omega
  have hkeven : Even k := ⟨g - 1, by omega⟩
  have hmaster := integral_triple_periodizedBernoulli hk ((m : ℝ) / 3) (2 * (m : ℝ) / 3)
  have hsum := tsum_int_pair_eq_six_chambers
    (summable_triple_bernoulli_rhs hk ((m : ℝ) / 3) (2 * (m : ℝ) / 3))
    (fun n hn => by
      have h0 : (-(n.1 + n.2) * n.1 * n.2 : ℤ) = 0 := by rcases hn with h | h | h <;> simp [h]
      rw [h0, Int.cast_zero, zero_pow (by omega), div_zero])
  have h6 : ∀ r : ℕ × ℕ,
      ∑ i : Fin 6,
        Complex.exp (2 * Real.pi * Complex.I *
          (((su3ChamberEmb (i, r)).1 : ℂ) * ((m : ℝ) / 3 : ℝ) +
            ((su3ChamberEmb (i, r)).2 : ℂ) * (2 * (m : ℝ) / 3 : ℝ))) /
          ((-((su3ChamberEmb (i, r)).1 + (su3ChamberEmb (i, r)).2) *
            (su3ChamberEmb (i, r)).1 * (su3ChamberEmb (i, r)).2 : ℤ) : ℂ) ^ k =
        (6 / (2 : ℂ) ^ k) *
          (su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ k) := fun r => by
    rcases r with ⟨p, q⟩
    have hterm : ∀ i : Fin 6,
        Complex.exp (2 * Real.pi * Complex.I *
          (((su3ChamberEmb (i, (p, q))).1 : ℂ) * ((m : ℝ) / 3 : ℝ) +
            ((su3ChamberEmb (i, (p, q))).2 : ℂ) * (2 * (m : ℝ) / 3 : ℝ))) /
          ((-((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) *
            (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 : ℤ) : ℂ) ^ k =
          su3Zeta ^ (m * irrepTriality p q) / ((2 : ℂ) * (irrepDim p q : ℂ)) ^ k := fun i => by
      have hden : ((-((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) *
          (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 : ℤ) : ℂ) ^ k =
          ((2 : ℂ) * (irrepDim p q : ℂ)) ^ k := by
        rw [su3ChamberEmb_prod i p q]
        push_cast; split_ifs
        · rw [mul_pow, mul_pow, hkeven.neg_pow]
        · rfl
      have hnum : Complex.exp (2 * Real.pi * Complex.I *
          (((su3ChamberEmb (i, (p, q))).1 : ℂ) * ((m : ℝ) / 3 : ℝ) +
            ((su3ChamberEmb (i, (p, q))).2 : ℂ) * (2 * (m : ℝ) / 3 : ℝ))) =
          su3Zeta ^ (m * irrepTriality p q) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
            (((su3ChamberEmb (i, (p, q))).1 : ℂ) * (((m : ℝ) / 3 : ℝ) : ℂ) +
              ((su3ChamberEmb (i, (p, q))).2 : ℂ) * (((2 * (m : ℝ) / 3 : ℝ) : ℂ))) =
            2 * Real.pi * Complex.I *
              (((su3ChamberEmb (i, (p, q))).1 + 2 * (su3ChamberEmb (i, (p, q))).2 : ℤ) : ℂ) /
              3 * (m : ℂ) by push_cast; ring,
          exp_z3_eq_zeta_pow]
        have htri : (((su3ChamberEmb (i, (p, q))).1 +
            2 * (su3ChamberEmb (i, (p, q))).2) % 3).toNat = irrepTriality p q := by
          unfold irrepTriality
          fin_cases i <;> simp only [su3ChamberEmb] <;> omega
        rw [htri]
      rw [hnum, hden]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    ring
  rw [hsum] at hmaster
  rw [tsum_congr h6] at hmaster
  rw [tsum_mul_left] at hmaster
  have hi_pow : Complex.I ^ (3 * k) = ((-1 : ℂ) ^ (g - 1)) := by
    rw [show 3 * k = 2 * (3 * (g - 1)) by omega, pow_mul, Complex.I_sq,
      show 3 * (g - 1) = 2 * (g - 1) + (g - 1) by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hsign : -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) * (6 / (2 : ℂ) ^ k) =
      (((-1 : ℝ) ^ g * 6 * (k ! : ℝ) ^ 3 /
        ((2 : ℝ) ^ k * (2 * Real.pi) ^ (3 * k)) : ℝ) : ℂ) := by
    rw [mul_pow, hi_pow]
    have hneg : -((1 : ℂ)) / (-1 : ℂ) ^ (g - 1) = (-1 : ℂ) ^ g := by
      have h1 : (-1 : ℂ) ^ g = -((-1 : ℂ) ^ (g - 1)) := by
        conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
        ring
      have hinv : ((-1 : ℂ) ^ (g - 1)) * ((-1 : ℂ) ^ (g - 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [h1, div_eq_iff (pow_ne_zero _ (by norm_num))]
      symm
      calc -((-1 : ℂ) ^ (g - 1)) * (-1 : ℂ) ^ (g - 1)
          = -((-1 : ℂ) ^ (g - 1) * (-1 : ℂ) ^ (g - 1)) := by ring
        _ = -1 := by rw [hinv]
    push_cast
    calc -((k ! : ℂ) ^ 3) / ((2 * Real.pi) ^ (3 * k) * (-1 : ℂ) ^ (g - 1)) * (6 / (2 : ℂ) ^ k)
        = (-(1 : ℂ) / (-1 : ℂ) ^ (g - 1)) *
            (6 * (k ! : ℂ) ^ 3 / ((2 : ℂ) ^ k * (2 * Real.pi) ^ (3 * k))) := by ring
      _ = (-1 : ℂ) ^ g *
            (6 * (k ! : ℂ) ^ 3 / ((2 : ℂ) ^ k * (2 * Real.pi) ^ (3 * k))) := by rw [hneg]
      _ = _ := by ring
  rw [show (∑' x : ℕ × ℕ, su3Zeta ^ (m * irrepTriality x.1 x.2) / (irrepDim x.1 x.2 : ℂ) ^ k) =
      su3WittenZetaC m k from rfl, ← su3WittenZeta_ofReal_eq m k, ← mul_assoc, hsign] at hmaster
  have hreal : ∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + (m : ℝ) / 3 : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + 2 * (m : ℝ) / 3 : ℝ) : UnitAddCircle)) =
      ((-1 : ℝ) ^ g * 6 * (k ! : ℝ) ^ 3 /
        ((2 : ℝ) ^ k * (2 * Real.pi) ^ (3 * k))) * su3WittenZeta m k := by
    exact_mod_cast hmaster
  have h3k : 3 * k = 6 * g - 6 := by omega
  change su3WittenZeta m k =
    (-1 : ℝ) ^ g * 2 ^ k * (2 * Real.pi) ^ (6 * g - 6) / (6 * ((k ! : ℝ) ^ 3)) * _
  rw [hreal, ← h3k]
  have hpi : (2 * Real.pi) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by positivity)
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (k ! : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  have hsg : (-1 : ℝ) ^ g * (-1 : ℝ) ^ g = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  field_simp [hpi, h2k, hf]
  rw [show ((-1 : ℝ) ^ g) ^ 2 = (-1 : ℝ) ^ g * (-1 : ℝ) ^ g by ring, hsg, mul_one]

/-! ### Exact Closed Forms (`g ∈ {2, 3, 4}`) and Rational Symplectic Volumes -/

private theorem deriv_term (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * x ^ n) x := by
  convert (hasDerivAt_pow (n + 1) x).const_mul c using 1
  simp only [Nat.add_sub_cancel]; ring

theorem bernoulliFun_three (x : ℝ) :
    bernoulliFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  let f : ℝ → ℝ := fun x => bernoulliFun 3 x - (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x)
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := fun x => by
    have h1 := hasDerivAt_bernoulliFun 3 x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x)
        (3 * x ^ 2 - 3 * x + 1 / 2) x :=
      ((((deriv_term 1 2 x).sub (deriv_term (3 / 2) 1 x)).add (deriv_term (1 / 2) 0 x))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
          simp only [Pi.add_apply, Pi.sub_apply]; ring))
        |>.congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv (by simp only [Nat.reduceSub, bernoulliFun_two]; push_cast; ring)
  have hc : ∀ x : ℝ, f x = f 0 :=
    fun x => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
  have hint : ∫ x in (0 : ℝ)..1, f x = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_bernoulliFun 3 _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_bernoulliFun_eq_zero (by decide),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => 1 / 4 * x ^ 4 - 1 / 2 * x ^ 3 + 1 / 4 * x ^ 2)
        (fun x _ =>
          ((((deriv_term (1 / 4) 3 x).sub (deriv_term (1 / 2) 2 x)).add (deriv_term (1 / 4) 1 x))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
              simp only [Pi.add_apply, Pi.sub_apply]))
            |>.congr_deriv (by push_cast; ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  have h0 : f 0 = 0 := by
    have : ∫ x in (0 : ℝ)..1, f x = f 0 := by simp [hc]
    linarith
  have hfx := hc x
  dsimp only [f] at hfx h0
  linarith

theorem bernoulliFun_four (x : ℝ) :
    bernoulliFun 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by
  let f : ℝ → ℝ := fun x => bernoulliFun 4 x - (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30)
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := fun x => by
    have h1 := hasDerivAt_bernoulliFun 4 x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30)
        (4 * x ^ 3 - 6 * x ^ 2 + 2 * x) x :=
      (((((deriv_term 1 3 x).sub (deriv_term 2 2 x)).add (deriv_term 1 1 x)).sub_const (1 / 30 : ℝ))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
          simp only [Pi.add_apply, Pi.sub_apply]; ring))
        |>.congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv
      (by simp only [Nat.reduceSub, bernoulliFun_three]; push_cast; ring)
  have hc : ∀ x : ℝ, f x = f 0 :=
    fun x => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
  have hint : ∫ x in (0 : ℝ)..1, f x = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_bernoulliFun 4 _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_bernoulliFun_eq_zero (by decide),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => 1 / 5 * x ^ 5 - 1 / 2 * x ^ 4 + 1 / 3 * x ^ 3 - 1 / 30 * x)
        (fun x _ =>
          (((((deriv_term (1 / 5) 4 x).sub (deriv_term (1 / 2) 3 x)).add
            (deriv_term (1 / 3) 2 x)).sub (deriv_term (1 / 30) 0 x))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
              simp only [Pi.add_apply, Pi.sub_apply]; ring))
            |>.congr_deriv (by push_cast; ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  have h0 : f 0 = 0 := by
    have : ∫ x in (0 : ℝ)..1, f x = f 0 := by simp [hc]
    linarith
  have hfx := hc x
  dsimp only [f] at hfx h0
  linarith

theorem bernoulliFun_five (x : ℝ) :
    bernoulliFun 5 x = x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  let f : ℝ → ℝ := fun x =>
    bernoulliFun 5 x - (x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x)
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := fun x => by
    have h1 := hasDerivAt_bernoulliFun 5 x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x)
        (5 * x ^ 4 - 10 * x ^ 3 + 5 * x ^ 2 - 1 / 6) x :=
      (((((deriv_term 1 4 x).sub (deriv_term (5 / 2) 3 x)).add (deriv_term (5 / 3) 2 x)).sub
        (deriv_term (1 / 6) 0 x))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
          simp only [Pi.add_apply, Pi.sub_apply]; ring))
        |>.congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv (by simp only [Nat.reduceSub, bernoulliFun_four]; push_cast; ring)
  have hc : ∀ x : ℝ, f x = f 0 :=
    fun x => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
  have hint : ∫ x in (0 : ℝ)..1, f x = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_bernoulliFun 5 _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_bernoulliFun_eq_zero (by decide),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => 1 / 6 * x ^ 6 - 1 / 2 * x ^ 5 + 5 / 12 * x ^ 4 - 1 / 12 * x ^ 2)
        (fun x _ =>
          (((((deriv_term (1 / 6) 5 x).sub (deriv_term (1 / 2) 4 x)).add
            (deriv_term (5 / 12) 3 x)).sub (deriv_term (1 / 12) 1 x))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
              simp only [Pi.add_apply, Pi.sub_apply]))
            |>.congr_deriv (by push_cast; ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  have h0 : f 0 = 0 := by
    have : ∫ x in (0 : ℝ)..1, f x = f 0 := by simp [hc]
    linarith
  have hfx := hc x
  dsimp only [f] at hfx h0
  linarith

theorem bernoulliFun_six (x : ℝ) :
    bernoulliFun 6 x = x ^ 6 - 3 * x ^ 5 + 5 / 2 * x ^ 4 - 1 / 2 * x ^ 2 + 1 / 42 := by
  let f : ℝ → ℝ := fun x =>
    bernoulliFun 6 x - (x ^ 6 - 3 * x ^ 5 + 5 / 2 * x ^ 4 - 1 / 2 * x ^ 2 + 1 / 42)
  have hd : ∀ x : ℝ, HasDerivAt f 0 x := fun x => by
    have h1 := hasDerivAt_bernoulliFun 6 x
    have h2 : HasDerivAt
        (fun x : ℝ => x ^ 6 - 3 * x ^ 5 + 5 / 2 * x ^ 4 - 1 / 2 * x ^ 2 + 1 / 42)
        (6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 - x) x :=
      ((((((deriv_term 1 5 x).sub (deriv_term 3 4 x)).add (deriv_term (5 / 2) 3 x)).sub
        (deriv_term (1 / 2) 1 x)).add_const (1 / 42 : ℝ))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
          simp only [Pi.add_apply, Pi.sub_apply]; ring))
        |>.congr_deriv (by push_cast; ring)
    exact (h1.sub h2).congr_deriv (by simp only [Nat.reduceSub, bernoulliFun_five]; push_cast; ring)
  have hc : ∀ x : ℝ, f x = f 0 :=
    fun x => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
  have hint : ∫ x in (0 : ℝ)..1, f x = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_bernoulliFun 6 _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_bernoulliFun_eq_zero (by decide),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => 1 / 7 * x ^ 7 - 1 / 2 * x ^ 6 + 1 / 2 * x ^ 5 -
          1 / 6 * x ^ 3 + 1 / 42 * x)
        (fun x _ =>
          ((((((deriv_term (1 / 7) 6 x).sub (deriv_term (1 / 2) 5 x)).add
            (deriv_term (1 / 2) 4 x)).sub (deriv_term (1 / 6) 2 x)).add
            (deriv_term (1 / 42) 0 x))
            |>.congr_of_eventuallyEq (Eventually.of_forall fun y => by
              simp only [Pi.add_apply, Pi.sub_apply]; ring))
            |>.congr_deriv (by push_cast; ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  have h0 : f 0 = 0 := by
    have : ∫ x in (0 : ℝ)..1, f x = f 0 := by simp [hc]
    linarith
  have hfx := hc x
  dsimp only [f] at hfx h0
  linarith

private theorem integral_bernoulli_thirds_symm {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + 1 / 3 : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + 2 / 3 : ℝ) : UnitAddCircle)) =
      3 * ∫ x in (0 : ℝ)..(1 / 3 : ℝ),
        bernoulliFun k x * bernoulliFun k (x + 1 / 3) * bernoulliFun k (x + 2 / 3) := by
  let f : ℝ → ℝ := fun x =>
    periodizedBernoulli k (x : UnitAddCircle) *
      periodizedBernoulli k (((x + 1 / 3 : ℝ) : UnitAddCircle)) *
      periodizedBernoulli k (((x + 2 / 3 : ℝ) : UnitAddCircle))
  have hf_cont : Continuous f := by
    have hc := periodizedBernoulli.continuous (k := k) (by omega)
    exact ((hc.comp continuous_quot_mk).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))
  have hper : ∀ x : ℝ, f (x + 1 / 3) = f x := fun x => by
    dsimp only [f]
    have h1 : x + 1 / 3 + 2 / 3 = x + ((1 : ℤ) : ℝ) := by push_cast; ring
    have h2 : x + 1 / 3 + 1 / 3 = x + 2 / 3 := by ring
    rw [h1, h2, periodizedBernoulli_coe_add_int]
    ring
  have h12 : ∫ x in (1 / 3 : ℝ)..(2 / 3 : ℝ), f x = ∫ x in (0 : ℝ)..(1 / 3 : ℝ), f x := by
    have hc := intervalIntegral.integral_comp_add_right f (1 / 3 : ℝ) (a := 0) (b := 1 / 3)
    simp only [zero_add, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num] at hc
    simpa only [hper] using hc.symm
  have h23 : ∫ x in (2 / 3 : ℝ)..1, f x = ∫ x in (0 : ℝ)..(1 / 3 : ℝ), f x := by
    have hc := intervalIntegral.integral_comp_add_right f (1 / 3 : ℝ) (a := 1 / 3) (b := 2 / 3)
    simp only [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num] at hc
    simpa only [hper, h12] using hc.symm
  have h01 : ∫ x in (0 : ℝ)..(1 / 3 : ℝ), f x =
      ∫ x in (0 : ℝ)..(1 / 3 : ℝ),
        bernoulliFun k x * bernoulliFun k (x + 1 / 3) * bernoulliFun k (x + 2 / 3) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hx
    by_cases hlt : x < 1 / 3
    · dsimp only [f]
      have ha : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact ⟨hx.1.le, by linarith⟩
      have hb : x + 1 / 3 ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact ⟨by linarith [hx.1], by linarith⟩
      have hc : x + 2 / 3 ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]; exact ⟨by linarith [hx.1], by linarith⟩
      rw [periodizedBernoulli, AddCircle.liftIco_coe_apply ha,
        AddCircle.liftIco_coe_apply hb, AddCircle.liftIco_coe_apply hc]
    · have hxe : x = 1 / 3 := by linarith [hx.2]
      subst hxe
      dsimp only [f]
      have ha : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
      have hb : (1 / 3 : ℝ) + 1 / 3 ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
      have hc : (((1 / 3 + 2 / 3 : ℝ) : UnitAddCircle)) = ((0 : ℝ) : UnitAddCircle) := by
        rw [show (1 / 3 + 2 / 3 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num,
          QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨1, by simp⟩
      rw [periodizedBernoulli, AddCircle.liftIco_coe_apply ha,
        AddCircle.liftIco_coe_apply hb, hc,
        AddCircle.liftIco_coe_apply (by norm_num : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1)),
        show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num,
        bernoulliFun_endpoints_eq_of_ne_one (by omega)]
  change ∫ x in (0 : ℝ)..1, f x = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (1 / 3))
      (hf_cont.intervalIntegrable (1 / 3) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (1 / 3) (2 / 3))
      (hf_cont.intervalIntegrable (2 / 3) 1), h12, h23, h01]
  ring

private theorem integral_bernoulli_zero_eq (k : ℕ) (hk : 2 ≤ k) :
    ∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + (0 : ℝ) / 3 : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + 2 * (0 : ℝ) / 3 : ℝ) : UnitAddCircle)) =
      ∫ x in (0 : ℝ)..1, bernoulliFun k x ^ 3 := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp only [zero_div, mul_zero, add_zero]
  by_cases hlt : x < 1
  · rw [periodizedBernoulli, AddCircle.liftIco_coe_apply
      (show x ∈ Set.Ico (0 : ℝ) (0 + 1) by rw [zero_add]; exact ⟨hx.1.le, hlt⟩)]; ring
  · have hxe : x = 1 := by linarith [hx.2]
    subst hxe
    have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]; exact ⟨1, by simp⟩
    rw [periodizedBernoulli, h10,
      AddCircle.liftIco_coe_apply (by norm_num : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1)),
      ← bernoulliFun_endpoints_eq_of_ne_one (by omega : k ≠ 1)]; ring

theorem su3WittenZeta_zero_two : su3WittenZeta 0 2 = 4 / 2835 * Real.pi ^ 6 := by
  have h := su3WittenZeta_eq_bernoulli (g := 2) (by decide) 0
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_zero, Nat.factorial] at h
  rw [h, integral_bernoulli_zero_eq 2 (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 7 : ℝ) * x ^ 7 + (-1 / 2 : ℝ) * x ^ 6 + (7 / 10 : ℝ) * x ^ 5 +
      (-1 / 2 : ℝ) * x ^ 4 + (7 / 36 : ℝ) * x ^ 3 + (-1 / 24 : ℝ) * x ^ 2 +
      (1 / 216 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..1, bernoulliFun 2 x ^ 3 = 1 / 3780 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := (((((((deriv_term (1 / 7) 6 x).add (deriv_term (-1 / 2) 5 x)).add
        (deriv_term (7 / 10) 4 x)).add (deriv_term (-1 / 2) 3 x)).add
        (deriv_term (7 / 36) 2 x)).add (deriv_term (-1 / 24) 1 x)).add
        (deriv_term (1 / 216) 0 x))
      convert hd using 1
      rw [bernoulliFun_two]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

theorem su3WittenZeta_one_two : su3WittenZeta 1 2 = 212 / 229635 * Real.pi ^ 6 := by
  have h := su3WittenZeta_eq_bernoulli (g := 2) (by decide) 1
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_one, mul_one, Nat.factorial] at h
  rw [h, integral_bernoulli_thirds_symm (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 7 : ℝ) * x ^ 7 + (-1 / 6 : ℝ) * x ^ 6 + (-1 / 90 : ℝ) * x ^ 5 +
      (1 / 18 : ℝ) * x ^ 4 + (-11 / 972 : ℝ) * x ^ 3 + (-1 / 648 : ℝ) * x ^ 2 +
      (1 / 1944 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..(1 / 3 : ℝ),
      bernoulliFun 2 x * bernoulliFun 2 (x + 1 / 3) * bernoulliFun 2 (x + 2 / 3) =
      53 / 918540 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := (((((((deriv_term (1 / 7) 6 x).add (deriv_term (-1 / 6) 5 x)).add
        (deriv_term (-1 / 90) 4 x)).add (deriv_term (1 / 18) 3 x)).add
        (deriv_term (-11 / 972) 2 x)).add (deriv_term (-1 / 648) 1 x)).add
        (deriv_term (1 / 1944) 0 x))
      convert hd using 1
      simp only [bernoulliFun_two]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

theorem su3WittenZeta_zero_four : su3WittenZeta 0 4 = 304 / 273648375 * Real.pi ^ 12 := by
  have h := su3WittenZeta_eq_bernoulli (g := 3) (by decide) 0
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_zero, Nat.factorial] at h
  rw [h, integral_bernoulli_zero_eq 4 (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 13 : ℝ) * x ^ 13 + (-1 / 2 : ℝ) * x ^ 12 + (15 / 11 : ℝ) * x ^ 11 +
      (-2 : ℝ) * x ^ 10 + (149 / 90 : ℝ) * x ^ 9 + (-7 / 10 : ℝ) * x ^ 8 +
      (2 / 35 : ℝ) * x ^ 7 + (1 / 15 : ℝ) * x ^ 6 + (-29 / 1500 : ℝ) * x ^ 5 +
      (-1 / 600 : ℝ) * x ^ 4 + (1 / 900 : ℝ) * x ^ 3 + (-1 / 27000 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..1, bernoulliFun 4 x ^ 3 = -19 / 13513500 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := ((((((((((((deriv_term (1 / 13) 12 x).add (deriv_term (-1 / 2) 11 x)).add
        (deriv_term (15 / 11) 10 x)).add (deriv_term (-2) 9 x)).add
        (deriv_term (149 / 90) 8 x)).add (deriv_term (-7 / 10) 7 x)).add
        (deriv_term (2 / 35) 6 x)).add (deriv_term (1 / 15) 5 x)).add
        (deriv_term (-29 / 1500) 4 x)).add (deriv_term (-1 / 600) 3 x)).add
        (deriv_term (1 / 900) 2 x)).add (deriv_term (-1 / 27000) 0 x))
      convert hd using 1
      rw [bernoulliFun_four]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

theorem su3WittenZeta_one_four :
    su3WittenZeta 1 4 = 17260336 / 16158662895375 * Real.pi ^ 12 := by
  have h := su3WittenZeta_eq_bernoulli (g := 3) (by decide) 1
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_one, mul_one, Nat.factorial] at h
  rw [h, integral_bernoulli_thirds_symm (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 13 : ℝ) * x ^ 13 + (-1 / 6 : ℝ) * x ^ 12 + (-1 / 99 : ℝ) * x ^ 11 +
      (2 / 9 : ℝ) * x ^ 10 + (-217 / 2430 : ℝ) * x ^ 9 + (-23 / 270 : ℝ) * x ^ 8 +
      (1258 / 25515 : ℝ) * x ^ 7 + (119 / 10935 : ℝ) * x ^ 6 +
      (-28703 / 3280500 : ℝ) * x ^ 5 + (-169 / 1312200 : ℝ) * x ^ 4 +
      (883 / 1968300 : ℝ) * x ^ 3 + (-169 / 19683000 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..(1 / 3 : ℝ),
      bernoulliFun 4 x * bernoulliFun 4 (x + 1 / 3) * bernoulliFun 4 (x + 2 / 3) =
      -1078771 / 2393875984500 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := ((((((((((((deriv_term (1 / 13) 12 x).add (deriv_term (-1 / 6) 11 x)).add
        (deriv_term (-1 / 99) 10 x)).add (deriv_term (2 / 9) 9 x)).add
        (deriv_term (-217 / 2430) 8 x)).add (deriv_term (-23 / 270) 7 x)).add
        (deriv_term (1258 / 25515) 6 x)).add (deriv_term (119 / 10935) 5 x)).add
        (deriv_term (-28703 / 3280500) 4 x)).add (deriv_term (-169 / 1312200) 3 x)).add
        (deriv_term (883 / 1968300) 2 x)).add (deriv_term (-169 / 19683000) 0 x))
      convert hd using 1
      simp only [bernoulliFun_four]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

theorem su3WittenZeta_zero_six : su3WittenZeta 0 6 = 131968 / 116937886440375 * Real.pi ^ 18 := by
  have h := su3WittenZeta_eq_bernoulli (g := 4) (by decide) 0
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_zero, Nat.factorial] at h
  rw [h, integral_bernoulli_zero_eq 6 (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 19 : ℝ) * x ^ 19 + (-1 / 2 : ℝ) * x ^ 18 + (69 / 34 : ℝ) * x ^ 17 +
      (-9 / 2 : ℝ) * x ^ 16 + (113 / 20 : ℝ) * x ^ 15 + (-27 / 8 : ℝ) * x ^ 14 +
      (-297 / 728 : ℝ) * x ^ 13 + (103 / 56 : ℝ) * x ^ 12 + (-61 / 88 : ℝ) * x ^ 11 +
      (-93 / 280 : ℝ) * x ^ 10 + (1 / 4 : ℝ) * x ^ 9 + (3 / 112 : ℝ) * x ^ 8 +
      (-355 / 8232 : ℝ) * x ^ 7 + (-1 / 1176 : ℝ) * x ^ 6 + (13 / 2940 : ℝ) * x ^ 5 +
      (-1 / 3528 : ℝ) * x ^ 3 + (1 / 74088 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..1, bernoulliFun 6 x ^ 3 = 1031 / 6844101264 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := (((((((((((((((((deriv_term (1 / 19) 18 x).add
        (deriv_term (-1 / 2) 17 x)).add (deriv_term (69 / 34) 16 x)).add
        (deriv_term (-9 / 2) 15 x)).add (deriv_term (113 / 20) 14 x)).add
        (deriv_term (-27 / 8) 13 x)).add (deriv_term (-297 / 728) 12 x)).add
        (deriv_term (103 / 56) 11 x)).add (deriv_term (-61 / 88) 10 x)).add
        (deriv_term (-93 / 280) 9 x)).add (deriv_term (1 / 4) 8 x)).add
        (deriv_term (3 / 112) 7 x)).add (deriv_term (-355 / 8232) 6 x)).add
        (deriv_term (-1 / 1176) 5 x)).add (deriv_term (13 / 2940) 4 x)).add
        (deriv_term (-1 / 3528) 2 x)).add (deriv_term (1 / 74088) 0 x))
      convert hd using 1
      rw [bernoulliFun_six]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

theorem su3WittenZeta_one_six :
    su3WittenZeta 1 6 = 5657109497216 / 5033792571928505760375 * Real.pi ^ 18 := by
  have h := su3WittenZeta_eq_bernoulli (g := 4) (by decide) 1
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_one, mul_one, Nat.factorial] at h
  rw [h, integral_bernoulli_thirds_symm (by decide)]
  let F : ℝ → ℝ := fun x =>
    (1 / 19 : ℝ) * x ^ 19 + (-1 / 6 : ℝ) * x ^ 18 + (-1 / 102 : ℝ) * x ^ 17 +
      (1 / 2 : ℝ) * x ^ 16 + (-487 / 1620 : ℝ) * x ^ 15 + (-41 / 72 : ℝ) * x ^ 14 +
      (276791 / 530712 : ℝ) * x ^ 13 + (12457 / 40824 : ℝ) * x ^ 12 +
      (-512297 / 1347192 : ℝ) * x ^ 11 + (-15959 / 204120 : ℝ) * x ^ 10 +
      (718741 / 4960116 : ℝ) * x ^ 9 + (5773 / 734832 : ℝ) * x ^ 8 +
      (-44082049 / 1458274104 : ℝ) * x ^ 7 + (-14641 / 208324872 : ℝ) * x ^ 6 +
      (1774039 / 520812180 : ℝ) * x ^ 5 + (-118555 / 624974616 : ℝ) * x ^ 3 +
      (14641 / 4374822312 : ℝ) * x ^ 1
  have hI : ∫ x in (0 : ℝ)..(1 / 3 : ℝ),
      bernoulliFun 6 x * bernoulliFun 6 (x + 1 / 3) * bernoulliFun 6 (x + 2 / 3) =
      44196167947 / 883848352821466032 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => by
      have hd := (((((((((((((((((deriv_term (1 / 19) 18 x).add
        (deriv_term (-1 / 6) 17 x)).add (deriv_term (-1 / 102) 16 x)).add
        (deriv_term (1 / 2) 15 x)).add (deriv_term (-487 / 1620) 14 x)).add
        (deriv_term (-41 / 72) 13 x)).add (deriv_term (276791 / 530712) 12 x)).add
        (deriv_term (12457 / 40824) 11 x)).add (deriv_term (-512297 / 1347192) 10 x)).add
        (deriv_term (-15959 / 204120) 9 x)).add (deriv_term (718741 / 4960116) 8 x)).add
        (deriv_term (5773 / 734832) 7 x)).add (deriv_term (-44082049 / 1458274104) 6 x)).add
        (deriv_term (-14641 / 208324872) 5 x)).add (deriv_term (1774039 / 520812180) 4 x)).add
        (deriv_term (-118555 / 624974616) 2 x)).add (deriv_term (14641 / 4374822312) 0 x))
      convert hd using 1
      simp only [bernoulliFun_six]; push_cast; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [F]; norm_num
  rw [hI]; norm_num; ring

/-- Normalized Haar volume `Vol_norm(SU(3)) = Vol_Tr(SU(3)) / (2π)^8 = √3 / (16 π³)`. -/
noncomputable def su3VolNorm : ℝ :=
  Real.sqrt 3 / (16 * Real.pi ^ 3)

/-- Atiyah–Bott–Goldman symplectic volume of the fixed-determinant moduli space `M_g^(m)(SU(3))`.
-/
noncomputable def su3ModuliVol (g m : ℕ) : ℝ :=
  3 * su3VolNorm ^ (2 * g - 2) * su3WittenZeta m (2 * g - 2)

/-- Atiyah–Bott–Goldman symplectic volume of the orbifold `M_g^(m)(PSU(3))`. -/
noncomputable def psu3ModuliVol (g m : ℕ) : ℝ :=
  su3ModuliVol g m / (3 : ℝ) ^ (2 * g)

theorem su3ModuliVol_two_zero : su3ModuliVol 2 0 = 1 / 20160 := by
  unfold su3ModuliVol su3VolNorm
  simp only [Nat.reduceMul, Nat.reduceSub, su3WittenZeta_zero_two, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.pi ^ 6 ≠ 0 := pow_ne_zero 6 Real.pi_ne_zero
  field_simp [hpi]; norm_num

theorem su3ModuliVol_two_one : su3ModuliVol 2 1 = 53 / 1632960 := by
  unfold su3ModuliVol su3VolNorm
  simp only [Nat.reduceMul, Nat.reduceSub, su3WittenZeta_one_two, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.pi ^ 6 ≠ 0 := pow_ne_zero 6 Real.pi_ne_zero
  field_simp [hpi]; norm_num

theorem psu3ModuliVol_two_one : psu3ModuliVol 2 1 = 53 / 132269760 := by
  unfold psu3ModuliVol
  rw [su3ModuliVol_two_one]
  norm_num

/-! ### Topological Limit, Universal Twisting Inequality, and Large-Genus Asymptotics -/

theorem tendsto_su3GenusZ_zero {g : ℕ} (hg : 2 ≤ g) (m : ℕ) :
    Tendsto (su3GenusZ g m) (𝓝[>] 0) (nhds (su3WittenZeta m (2 * g - 2) : ℂ)) := by
  rw [su3WittenZeta_ofReal_eq]
  unfold su3WittenZetaC
  have hbound : Summable (fun r : ℕ × ℕ => ((irrepDim r.1 r.2 : ℝ) ^ (2 * g - 2))⁻¹) :=
    summable_inv_irrepDim_pow (by omega)
  let F : ℝ → ℕ × ℕ → ℂ := fun t r =>
    su3Zeta ^ (m * irrepTriality r.1 r.2) *
      (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)) *
      Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
  have hlim : Tendsto (fun t : ℝ => ∑' r : ℕ × ℕ, F t r) (𝓝[>] 0)
      (nhds (∑' r : ℕ × ℕ, su3Zeta ^ (m * irrepTriality r.1 r.2) /
        (irrepDim r.1 r.2 : ℂ) ^ (2 * g - 2))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun r => ?_) ?_
    · have hexp_lim : Tendsto (fun t : ℝ =>
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) (𝓝[>] 0) (nhds 1) := by
        have hc : Continuous (fun t : ℝ =>
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.div_const 2).neg).mul continuous_const)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hterm := hexp_lim.const_mul
        (su3Zeta ^ (m * irrepTriality r.1 r.2) * (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)))
      rw [mul_one] at hterm
      have heq : su3Zeta ^ (m * irrepTriality r.1 r.2) *
          (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ)) =
          su3Zeta ^ (m * irrepTriality r.1 r.2) / (irrepDim r.1 r.2 : ℂ) ^ (2 * g - 2) := by
        rw [div_eq_mul_inv, show 2 - 2 * (g : ℤ) = -(((2 * g - 2 : ℕ) : ℤ)) by omega,
          zpow_neg, zpow_natCast]
      rw [heq] at hterm
      exact hterm.congr fun t => by dsimp only [F]; rw [← heq]
    · filter_upwards [self_mem_nhdsWithin] with t ht r
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_su3Zeta_pow, one_mul, norm_zpow, Complex.norm_natCast,
        Complex.norm_exp]
      have hre : (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re =
          -(t / 2) * irrepCasimir r.1 r.2 := by simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [hre]
      have hexp_le : Real.exp (-(t / 2) * irrepCasimir r.1 r.2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hc := irrepCasimir_nonneg r.1 r.2
        have ht0 : 0 < t := ht
        nlinarith
      have hd_eq : (irrepDim r.1 r.2 : ℝ) ^ (2 - 2 * (g : ℤ)) =
          ((irrepDim r.1 r.2 : ℝ) ^ (2 * g - 2))⁻¹ := by
        rw [show 2 - 2 * (g : ℤ) = -(((2 * g - 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
      rw [hd_eq]
      exact mul_le_of_le_one_right (by positivity) hexp_le
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (su3GenusZ_eq_tsum g m ht).symm

private theorem irrepDim_ge_six_of_not_small {r : ℕ × ℕ}
    (h0 : r ≠ (0, 0)) (h1 : r ≠ (1, 0)) (h2 : r ≠ (0, 1)) : 6 ≤ irrepDim r.1 r.2 := by
  have h2d := two_mul_irrepDim r.1 r.2
  have hsum : 2 ≤ r.1 + r.2 := by
    by_contra h
    have : r.1 + r.2 = 0 ∨ r.1 + r.2 = 1 := by omega
    rcases this with hs | hs
    · exact h0 (Prod.ext (by omega) (by omega))
    · by_cases hp : r.1 = 1
      · exact h1 (Prod.ext hp (by omega))
      · exact h2 (Prod.ext (by omega) (by omega))
  have hprod : 12 ≤ (r.1 + 1) * (r.2 + 1) * (r.1 + r.2 + 2) := by
    have h12 : 3 ≤ (r.1 + 1) * (r.2 + 1) := by nlinarith
    have h3 : 4 ≤ r.1 + r.2 + 2 := by omega
    exact Nat.mul_le_mul h12 h3
  omega

private theorem irrepDim_one_zero_val : irrepDim 1 0 = 3 := by
  have := two_mul_irrepDim 1 0; omega

private theorem irrepDim_zero_one_val : irrepDim 0 1 = 3 := by
  have := two_mul_irrepDim 0 1; omega

private theorem tsum_split_three {α : Type*} [DecidableEq α] {f : α → ℝ} (hf : Summable f)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑' x, f x = (∑ x ∈ ({a, b, c} : Finset α), f x) +
      ∑' x, if x ∈ ({a, b, c} : Finset α) then 0 else f x := by
  have h1 := hf.tsum_eq_add_tsum_ite a
  have hf1 : Summable (fun x => if x = a then 0 else f x) :=
    Summable.of_norm_bounded hf.abs fun x => by split_ifs <;> simp [Real.norm_eq_abs]
  have h2 := hf1.tsum_eq_add_tsum_ite b
  have hf2 : Summable (fun x => if x = b then 0 else if x = a then 0 else f x) :=
    Summable.of_norm_bounded hf.abs fun x => by split_ifs <;> simp [Real.norm_eq_abs]
  have h3 := hf2.tsum_eq_add_tsum_ite c
  simp only [hab.symm, hac.symm, hbc.symm, ↓reduceIte] at h2 h3
  have hfin : ∑ x ∈ ({a, b, c} : Finset α), f x = f a + f b + f c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  rw [h1, h2, h3, hfin, show (∑' x, if x = c then 0 else if x = b then 0 else
      if x = a then 0 else f x) = ∑' x, if x ∈ ({a, b, c} : Finset α) then 0 else f x from
    tsum_congr fun x => by
      by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;> simp [ha, hb, hc]]
  ring

/-- Large-genus asymptotic expansion:
`|ζ_{SU(3)}^{(m)}(2g - 2) - (1 + 2 cos(2πm/3) · 3^{-(2g-2)})| ≤ 6 · 6^{-(2g-2)}` for all `g ≥ 2`.
-/
theorem su3WittenZeta_large_genus_bound {g : ℕ} (hg : 2 ≤ g) (m : ℕ) :
    |su3WittenZeta m (2 * g - 2) -
        (1 + 2 * Real.cos (2 * Real.pi * (m : ℝ) / 3) / (3 : ℝ) ^ (2 * g - 2))| ≤
      6 / (6 : ℝ) ^ (2 * g - 2) := by
  let s : ℕ := 2 * g - 2
  have hs : 2 ≤ s := by omega
  let S₃ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
  let a : ℕ × ℕ → ℝ := fun r =>
    Real.cos (2 * Real.pi * ((m * irrepTriality r.1 r.2 : ℕ) : ℝ) / 3) /
      (irrepDim r.1 r.2 : ℝ) ^ s
  let b : ℕ × ℕ → ℝ := fun r => ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹
  have ha_sum : Summable a :=
    Summable.of_norm_bounded (summable_inv_irrepDim_pow hs) fun r => by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_div,
        show |(irrepDim r.1 r.2 : ℝ) ^ s| = (irrepDim r.1 r.2 : ℝ) ^ s from
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
        div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.abs_cos_le_one _)
  have hcos_sum : ∑ r ∈ S₃, a r =
      1 + 2 * Real.cos (2 * Real.pi * (m : ℝ) / 3) / (3 : ℝ) ^ s := by
    have h01 : (0, 0) ∉ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) := by decide
    have h12 : (1, 0) ∉ ({(0, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [show S₃ = insert (0, 0) (insert (1, 0) {(0, 1)}) from rfl,
      Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    dsimp only [a]
    have ht00 : irrepTriality 0 0 = 0 := by unfold irrepTriality; norm_num
    have ht10 : irrepTriality 1 0 = 1 := by unfold irrepTriality; norm_num
    have ht01 : irrepTriality 0 1 = 2 := by unfold irrepTriality; norm_num
    have hcos2 : Real.cos (2 * Real.pi * ((m * 2 : ℕ) : ℝ) / 3) =
        Real.cos (2 * Real.pi * (m : ℝ) / 3) := by
      have : 2 * Real.pi * ((m * 2 : ℕ) : ℝ) / 3 =
          -(2 * Real.pi * (m : ℝ) / 3) + ((m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [ht00, ht10, ht01, irrepDim_zero_zero, irrepDim_one_zero_val, irrepDim_zero_one_val, hcos2]
    simp only [mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, Nat.cast_one, one_pow, div_one,
      mul_one, Nat.cast_ofNat]
    ring
  have hsplit_a : su3WittenZeta m s =
      (∑ r ∈ S₃, a r) + ∑' r : ℕ × ℕ, if r ∈ S₃ then 0 else a r := by
    rw [su3WittenZeta_eq_tsum_cos m hs]
    exact tsum_split_three ha_sum (by decide) (by decide) (by decide)
  rw [hsplit_a, hcos_sum, add_sub_cancel_left]
  have htail_bd : |∑' r : ℕ × ℕ, if r ∈ S₃ then 0 else a r| ≤
      ∑' r : ℕ × ℕ, if r ∈ S₃ then 0 else (6 : ℝ) ^ (2 - (s : ℤ)) * b r := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum ?_ ?_ ?_)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
        (summable_inv_irrepDim_pow hs)
      split_ifs
      · simp only [norm_zero]; exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
      · dsimp only [a]
        rw [Real.norm_eq_abs, abs_div,
          show |(irrepDim r.1 r.2 : ℝ) ^ s| = (irrepDim r.1 r.2 : ℝ) ^ s from
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
          (Real.abs_cos_le_one _)
    · intro r
      split_ifs with hr
      · simp only [norm_zero]; exact le_rfl
      · have hnot : r ≠ (0, 0) ∧ r ≠ (1, 0) ∧ r ≠ (0, 1) := by
          simp only [S₃, Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hr
        have hd6 : (6 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by
          exact_mod_cast irrepDim_ge_six_of_not_small hnot.1 hnot.2.1 hnot.2.2
        dsimp only [a, b]
        rw [Real.norm_eq_abs, abs_div,
          show |(irrepDim r.1 r.2 : ℝ) ^ s| = (irrepDim r.1 r.2 : ℝ) ^ s from
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
          div_eq_mul_inv]
        refine (mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
          (Real.abs_cos_le_one _)).trans ?_
        have hpow : (6 : ℝ) ^ (s - 2) * (irrepDim r.1 r.2 : ℝ) ^ 2 ≤
            (irrepDim r.1 r.2 : ℝ) ^ s := by
          calc (6 : ℝ) ^ (s - 2) * (irrepDim r.1 r.2 : ℝ) ^ 2
              ≤ (irrepDim r.1 r.2 : ℝ) ^ (s - 2) * (irrepDim r.1 r.2 : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd6 _) (sq_nonneg _)
            _ = (irrepDim r.1 r.2 : ℝ) ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
        have hz : (6 : ℝ) ^ (2 - (s : ℤ)) = ((6 : ℝ) ^ (s - 2))⁻¹ := by
          rw [show (2 : ℤ) - (s : ℤ) = -(((s - 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
        rw [hz, ← mul_inv]
        exact inv_anti₀ (by positivity) hpow
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
        (summable_inv_irrepDim_pow hs)
      split_ifs
      · simp only [norm_zero]; exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
      · dsimp only [a]
        rw [Real.norm_eq_abs, abs_div,
          show |(irrepDim r.1 r.2 : ℝ) ^ s| = (irrepDim r.1 r.2 : ℝ) ^ s from
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
          (Real.abs_cos_le_one _)
    · refine Summable.of_nonneg_of_le
        (fun r => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (zpow_nonneg (by norm_num) _) (inv_nonneg.mpr (sq_nonneg _)))
        (fun r => by
          split_ifs
          · exact mul_nonneg (zpow_nonneg (by norm_num) _) (inv_nonneg.mpr (sq_nonneg _))
          · exact le_rfl)
        (summable_inv_irrepDim_sq.mul_left ((6 : ℝ) ^ (2 - (s : ℤ))))
  have htail2 : ∑' r : ℕ × ℕ, (if r ∈ S₃ then 0 else b r) = su3WittenZeta 0 2 - 11 / 9 := by
    have hsplit_b : ∑' r : ℕ × ℕ, b r =
        (∑ r ∈ S₃, b r) + ∑' r : ℕ × ℕ, if r ∈ S₃ then 0 else b r :=
      tsum_split_three summable_inv_irrepDim_sq (by decide) (by decide) (by decide)
    have hz02 : su3WittenZeta 0 2 = ∑' r : ℕ × ℕ, b r := by
      rw [su3WittenZeta_eq_tsum_cos 0 (by decide)]
      refine tsum_congr fun r => by simp [b, one_div]
    have hS3 : ∑ r ∈ S₃, b r = 11 / 9 := by
      have h01 : (0, 0) ∉ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) := by decide
      have h12 : (1, 0) ∉ ({(0, 1)} : Finset (ℕ × ℕ)) := by decide
      rw [show S₃ = insert (0, 0) (insert (1, 0) {(0, 1)}) from rfl,
        Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      dsimp only [b]
      rw [irrepDim_zero_zero, irrepDim_one_zero_val, irrepDim_zero_one_val]
      norm_num
    rw [hz02, hsplit_b, hS3]; ring
  have hnum : 36 * (su3WittenZeta 0 2 - 11 / 9) ≤ 6 := by
    rw [su3WittenZeta_zero_two]
    have hpi : Real.pi ^ 6 ≤ (3.15 : ℝ) ^ 6 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 6
    nlinarith
  have hpull : (∑' r : ℕ × ℕ, if r ∈ S₃ then 0 else (6 : ℝ) ^ (2 - (s : ℤ)) * b r) =
      (6 : ℝ) ^ (2 - (s : ℤ)) * ∑' r : ℕ × ℕ, (if r ∈ S₃ then 0 else b r) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun r => by split_ifs <;> ring
  refine htail_bd.trans ?_
  rw [hpull, htail2]
  have hz : (6 : ℝ) ^ (2 - (s : ℤ)) = 36 / (6 : ℝ) ^ s := by
    rw [show (2 : ℤ) - (s : ℤ) = (2 : ℤ) + -(s : ℤ) by omega,
      zpow_add₀ (by norm_num : (6 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
    norm_num; ring
  rw [hz]
  have : 36 / (6 : ℝ) ^ s * (su3WittenZeta 0 2 - 11 / 9) =
      (36 * (su3WittenZeta 0 2 - 11 / 9)) / (6 : ℝ) ^ s := by ring
  rw [this]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Universal twisting inequality: `ζ_{SU(3)}^{(1)}(2g - 2) < 1 < ζ_{SU(3)}^{(0)}(2g - 2)`
for all `g ≥ 2`. -/
theorem su3WittenZeta_twisted_lt_one_lt_untwisted {g : ℕ} (hg : 2 ≤ g) :
    su3WittenZeta 1 (2 * g - 2) < 1 ∧ 1 < su3WittenZeta 0 (2 * g - 2) := by
  let s : ℕ := 2 * g - 2
  have hs : 2 ≤ s := by omega
  constructor
  · by_cases hg2 : g = 2
    · subst hg2
      simp only [Nat.reduceMul, Nat.reduceSub, su3WittenZeta_one_two]
      have hpi : Real.pi ^ 6 ≤ (3.15 : ℝ) ^ 6 :=
        pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 6
      nlinarith
    · have hs4 : 4 ≤ s := by omega
      have hbd := su3WittenZeta_large_genus_bound hg 1
      have hcos : Real.cos (2 * Real.pi * (1 : ℝ) / 3) = -1 / 2 := by
        rw [mul_one, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      rw [Nat.cast_one, hcos] at hbd
      have hle := (abs_le.mp hbd).2
      have hdiff : 6 / (6 : ℝ) ^ s < 1 / (3 : ℝ) ^ s := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
        have h6 : (6 : ℝ) ^ s = (2 : ℝ) ^ s * (3 : ℝ) ^ s := by rw [← mul_pow]; norm_num
        have h2s : (16 : ℝ) ≤ (2 : ℝ) ^ s := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs4
        rw [h6]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) s]
      change su3WittenZeta 1 s - (1 + 2 * (-1 / 2) / (3 : ℝ) ^ s) ≤ 6 / (6 : ℝ) ^ s at hle
      have hsimp : 2 * (-1 / 2 : ℝ) / (3 : ℝ) ^ s = -(1 / (3 : ℝ) ^ s) := by ring
      rw [hsimp] at hle
      change su3WittenZeta 1 s < 1
      linarith
  · rw [su3WittenZeta_eq_tsum_cos 0 hs]
    have hsum : Summable (fun r : ℕ × ℕ => ((irrepDim r.1 r.2 : ℝ) ^ s)⁻¹) :=
      summable_inv_irrepDim_pow hs
    have heq : (fun r : ℕ × ℕ =>
        Real.cos (2 * Real.pi * ((0 * irrepTriality r.1 r.2 : ℕ) : ℝ) / 3) /
          (irrepDim r.1 r.2 : ℝ) ^ s) = fun r => ((irrepDim r.1 r.2 : ℝ) ^ s)⁻¹ := by
      funext r; simp [one_div]
    rw [heq]
    have hle := hsum.sum_le_tsum ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) (fun _ _ => by positivity)
    have hne : (0, 0) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by decide
    rw [Finset.sum_insert hne, Finset.sum_singleton, irrepDim_zero_zero,
      irrepDim_one_zero_val] at hle
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ s)⁻¹ := by positivity
    simp only [Nat.cast_one, one_pow, inv_one, Nat.cast_ofNat] at hle
    linarith

end

end BotgeAnalysisLean
