/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.SobolevMultipliers
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 1D periodic bump, Friedrichs mollifier kernel, and periodic partition of unity

Foundational smooth periodic cutoffs for Part III (`PeriodicMollifier.lean`,
`LipschitzGarding.lean`, `LipschitzMetric.lean`, and `SmoothMetric.lean`):

* **1D smooth bump** `bump1D` built from `Real.smoothTransition`, supported in `(-1/3, 1/3)` and
  equal to `1` on `[-1/6, 1/6]`, manifestly even, normalized to unit integral, with finite
  derivative `L¹` constant `bumpDerivL1`.
* **1D `ℤ`-periodic Friedrichs mollifier** `mollifier1D ε` (`0 < ε ≤ 1/2`), smooth, even,
  nonnegative, unit integral, exact derivative `L¹` norm `bumpDerivL1 / ε`, and Fourier coefficients
  `mollifier1DCoeff ε m` satisfying `‖c_m(ε)‖ ≤ 1`, `‖c_m(ε) - 1‖ ≤ 2π |m| ε`, and
  `|2π m| ‖c_m(ε)‖ ≤ bumpDerivL1 / ε`.
* **Tensor-product smooth periodic quadratic partition of unity** `pou n N hN α : SmoothPeriodic n`
  (`3 ≤ N`, `α : Fin n → Fin N`) with `∑ α, (pou n N hN α x)^2 = 1` everywhere and coordinate
  support bound `|x i - (α i / N + k i)| < 1 / N`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ContDiff BigOperators
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Flat

theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    have hrew : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem contDiff_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (0 : ℝ)))
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: 1D smooth bump and periodic mollifier kernel -/

/-- Manifestly even 1D smooth bump supported in `(-1/3, 1/3)` and equal to `1` on `[-1/6, 1/6]`. -/
def bumpSym (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 6 * t) * Real.smoothTransition (2 + 6 * t)

theorem bumpSym_contDiff : ContDiff ℝ ∞ bumpSym :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem bumpSym_even (t : ℝ) : bumpSym (-t) = bumpSym t := by
  dsimp only [bumpSym]
  rw [show 2 - 6 * -t = 2 + 6 * t by ring, show 2 + 6 * -t = 2 - 6 * t by ring, mul_comm]

theorem bumpSym_nonneg (t : ℝ) : 0 ≤ bumpSym t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bumpSym_zero_of_le_abs {t : ℝ} (ht : 1 / 3 ≤ |t|) : bumpSym t = 0 := by
  dsimp only [bumpSym]
  rcases le_abs.mp ht with hpos | hneg
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 6 * t) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 + 6 * t) (by linarith), mul_zero]

theorem bumpSym_support_bound {t : ℝ} (ht : bumpSym t ≠ 0) : |t| < 1 / 3 := by
  by_contra hge; push Not at hge
  exact ht (bumpSym_zero_of_le_abs hge)

theorem bumpSym_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 6) : bumpSym t = 1 := by
  rcases abs_le.mp ht with ⟨h1, h2⟩
  dsimp only [bumpSym]
  rw [Real.smoothTransition.one_of_one_le (x := 2 - 6 * t) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 2 + 6 * t) (by linarith), mul_one]

/-- Normalization integral `∫_{-1/2}^{1/2} bumpSym t dt > 0`. -/
def bumpNorm : ℝ := ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), bumpSym t

theorem bumpNorm_pos : 0 < bumpNorm := by
  have hcont : Continuous bumpSym := bumpSym_contDiff.continuous
  have h1 : ∫ t in (-1 / 6 : ℝ)..(1 / 6 : ℝ), bumpSym t = 1 / 3 := by
    have heq : ∀ t ∈ Set.uIcc (-1 / 6 : ℝ) (1 / 6 : ℝ), bumpSym t = 1 := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 6 : ℝ) ≤ 1 / 6)] at ht
      exact bumpSym_one_of_abs_le (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hsplit : bumpNorm =
      (∫ t in (-1 / 2 : ℝ)..(-1 / 6 : ℝ), bumpSym t) +
      (∫ t in (-1 / 6 : ℝ)..(1 / 6 : ℝ), bumpSym t) +
      (∫ t in (1 / 6 : ℝ)..(1 / 2 : ℝ), bumpSym t) := by
    dsimp only [bumpNorm]
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1 / 2) (-1 / 6))
          (hcont.intervalIntegrable (-1 / 6) (1 / 6))]
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1 / 2) (1 / 6))
          (hcont.intervalIntegrable (1 / 6) (1 / 2))]
  have hnn1 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(-1 / 6 : ℝ), bumpSym t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => bumpSym_nonneg t
  have hnn2 : 0 ≤ ∫ t in (1 / 6 : ℝ)..(1 / 2 : ℝ), bumpSym t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => bumpSym_nonneg t
  linarith

/-- Normalized even 1D smooth bump supported in `(-1/3, 1/3)` with unit integral. -/
def bump1D (t : ℝ) : ℝ := bumpSym t / bumpNorm

theorem bump1D_contDiff : ContDiff ℝ ∞ bump1D :=
  bumpSym_contDiff.div_const bumpNorm

theorem bump1D_even (t : ℝ) : bump1D (-t) = bump1D t := by
  dsimp only [bump1D]; rw [bumpSym_even]

theorem bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  div_nonneg (bumpSym_nonneg t) bumpNorm_pos.le

theorem bump1D_support_bound {t : ℝ} (ht : bump1D t ≠ 0) : |t| < 1 / 3 :=
  bumpSym_support_bound fun h0 => ht (by simp [bump1D, h0])

theorem bump1D_zero_of_le_abs {t : ℝ} (ht : 1 / 3 ≤ |t|) : bump1D t = 0 := by
  dsimp only [bump1D]; rw [bumpSym_zero_of_le_abs ht, zero_div]

theorem bump1D_integral_eq_one : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), bump1D t = 1 := by
  dsimp only [bump1D]
  rw [intervalIntegral.integral_div,
    show ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), bumpSym t = bumpNorm from rfl,
    div_self bumpNorm_pos.ne']

theorem bump1D_integral_eq_one_of_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    ∫ t in (-a)..a, bump1D t = 1 := by
  have hcont : Continuous bump1D := bump1D_contDiff.continuous
  have h1 : ∫ t in (-a)..(-1 / 2 : ℝ), bump1D t = 0 := by
    have heq : ∀ t ∈ Set.uIcc (-a) (-1 / 2 : ℝ), bump1D t = 0 := fun t ht => by
      rw [Set.uIcc_of_le (by linarith : -a ≤ -1 / 2)] at ht
      exact bump1D_zero_of_le_abs (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have h2 : ∫ t in (1 / 2 : ℝ)..a, bump1D t = 0 := by
    have heq : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) a, bump1D t = 0 := fun t ht => by
      rw [Set.uIcc_of_le ha] at ht
      exact bump1D_zero_of_le_abs (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-a) (-1 / 2))
        (hcont.intervalIntegrable (-1 / 2) a),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1 / 2) (1 / 2))
        (hcont.intervalIntegrable (1 / 2) a),
      h1, h2, bump1D_integral_eq_one]
  ring

/-- Finite `L¹` norm of `deriv bump1D` on `[-1/2, 1/2]`. -/
def bumpDerivL1 : ℝ := ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |deriv bump1D t|

theorem bumpDerivL1_nonneg : 0 ≤ bumpDerivL1 :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _

theorem deriv_bump1D_contDiff : Continuous (deriv bump1D) :=
  (bump1D_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv (by simp)

theorem deriv_bump1D_zero_of_le_abs {t : ℝ} (ht : 1 / 3 ≤ |t|) : deriv bump1D t = 0 := by
  by_cases hgt : 1 / 3 < |t|
  · have hev : bump1D =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
      exact bump1D_zero_of_le_abs hy.le
    exact hev.deriv_eq.trans (by simp)
  · have hmin : IsLocalMin bump1D t := by
      filter_upwards with y
      rw [bump1D_zero_of_le_abs ht]
      exact bump1D_nonneg y
    exact hmin.deriv_eq_zero

theorem deriv_bump1D_L1_eq_of_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    ∫ t in (-a)..a, |deriv bump1D t| = bumpDerivL1 := by
  have hcont : Continuous (fun t => |deriv bump1D t|) := continuous_abs.comp deriv_bump1D_contDiff
  have h1 : ∫ t in (-a)..(-1 / 2 : ℝ), |deriv bump1D t| = 0 := by
    have heq : ∀ t ∈ Set.uIcc (-a) (-1 / 2 : ℝ), |deriv bump1D t| = 0 := fun t ht => by
      rw [Set.uIcc_of_le (by linarith : -a ≤ -1 / 2)] at ht
      rw [deriv_bump1D_zero_of_le_abs
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]), abs_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have h2 : ∫ t in (1 / 2 : ℝ)..a, |deriv bump1D t| = 0 := by
    have heq : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) a, |deriv bump1D t| = 0 := fun t ht => by
      rw [Set.uIcc_of_le ha] at ht
      rw [deriv_bump1D_zero_of_le_abs
        (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]), abs_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-a) (-1 / 2))
        (hcont.intervalIntegrable (-1 / 2) a),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1 / 2) (1 / 2))
        (hcont.intervalIntegrable (1 / 2) a),
      h1, h2]
  dsimp only [bumpDerivL1]; ring

/-- 1D `ℤ`-periodic Friedrichs mollifier `ρ_ε(t) = ε⁻¹ bump1D((t - round t) / ε)`. -/
def mollifier1D (ε : ℝ) (t : ℝ) : ℝ :=
  ε⁻¹ * bump1D ((t - (round t : ℝ)) / ε)

theorem mollifier1D_periodic (ε : ℝ) (t : ℝ) (k : ℤ) :
    mollifier1D ε (t + (k : ℝ)) = mollifier1D ε t := by
  dsimp only [mollifier1D]
  have hr : round (t + (k : ℝ)) = round t + k := by
    rw [round_eq, round_eq, add_assoc, add_comm (k : ℝ) (1 / 2 : ℝ), ← add_assoc,
      Int.floor_add_intCast]
  rw [hr, Int.cast_add]; ring_nf

/-- Exact local formula for `mollifier1D ε` around `t ∈ (k - 1/2, k + 1/2)`. -/
theorem mollifier1D_eq_shift {ε : ℝ} {t : ℝ} {k : ℤ}
    (ht : |t - (k : ℝ)| < 1 / 2) :
    mollifier1D ε t = ε⁻¹ * bump1D ((t - (k : ℝ)) / ε) := by
  dsimp only [mollifier1D]
  have hlt : -(1 / 2 : ℝ) < t - (k : ℝ) ∧ t - (k : ℝ) < 1 / 2 := abs_lt.mp ht
  have hfl : ⌊t + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [round_eq, hfl]

theorem mollifier1D_zero_at_half {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (k : ℤ) :
    mollifier1D ε ((k : ℝ) + 1 / 2) = 0 := by
  dsimp only [mollifier1D]
  have hr : round ((k : ℝ) + 1 / 2) = k + 1 := by
    rw [round_eq, show (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [hr]
  have hge : 1 / 3 ≤ |(((k : ℝ) + 1 / 2) - ((k + 1 : ℤ) : ℝ)) / ε| := by
    have heq : (k : ℝ) + 1 / 2 - ((k + 1 : ℤ) : ℝ) = -1 / 2 := by push_cast; ring
    rw [heq, abs_div, abs_of_pos hε.1, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, le_div_iff₀ hε.1]
    linarith [hε.2]
  rw [bump1D_zero_of_le_abs hge, mul_zero]

private theorem abs_sub_round_lt_half {t : ℝ} (hhalf : ¬∃ k : ℤ, t = (k : ℝ) + 1 / 2) :
    |t - (round t : ℝ)| < 1 / 2 := by
  have hfl : (round t : ℝ) ≤ t + 1 / 2 := by rw [round_eq]; exact Int.floor_le _
  have hfl' : t + 1 / 2 < (round t : ℝ) + 1 := by rw [round_eq]; exact Int.lt_floor_add_one _
  have hne : t ≠ ((round t - 1 : ℤ) : ℝ) + 1 / 2 := fun h => hhalf ⟨round t - 1, h⟩
  push_cast at hne
  rw [abs_lt]; constructor
  · by_contra h; exact hne (by linarith)
  · linarith

theorem mollifier1D_even {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (t : ℝ) :
    mollifier1D ε (-t) = mollifier1D ε t := by
  by_cases hhalf : ∃ k : ℤ, t = (k : ℝ) + 1 / 2
  · rcases hhalf with ⟨k, rfl⟩
    rw [mollifier1D_zero_at_half hε k,
      show -((k : ℝ) + 1 / 2) = ((-k - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring,
      mollifier1D_zero_at_half hε (-k - 1)]
  · have hlt := abs_sub_round_lt_half hhalf
    have hlt_neg : |-t - ((-round t : ℤ) : ℝ)| < 1 / 2 := by
      have heq : -t - ((-round t : ℤ) : ℝ) = -(t - (round t : ℝ)) := by push_cast; ring
      rw [heq, abs_neg]; exact hlt
    rw [mollifier1D_eq_shift hlt, mollifier1D_eq_shift hlt_neg]
    have heq : (-t - ((-round t : ℤ) : ℝ)) / ε = -((t - (round t : ℝ)) / ε) := by push_cast; ring
    rw [heq, bump1D_even]

theorem mollifier1D_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ mollifier1D ε t :=
  mul_nonneg (inv_nonneg.mpr hε.le) (bump1D_nonneg _)

theorem abs_sub_round_ge_quarter {k : ℤ} {y : ℝ} (hy : |y - ((k : ℝ) + 1 / 2)| < 1 / 4) :
    1 / 4 ≤ |y - (round y : ℝ)| := by
  have h1 : 1 / 2 ≤ |((k : ℝ) + 1 / 2) - (round y : ℝ)| := by
    by_cases hle : round y ≤ k
    · have : (round y : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ (round y : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ round y)
      rw [abs_of_nonpos (by linarith)]; linarith
  have htri := abs_sub_abs_le_abs_sub (((k : ℝ) + 1 / 2) - (round y : ℝ)) (y - (round y : ℝ))
  have heq : ((k : ℝ) + 1 / 2) - (round y : ℝ) - (y - (round y : ℝ)) =
      -(y - ((k : ℝ) + 1 / 2)) := by ring
  rw [heq, abs_neg] at htri
  linarith

theorem mollifier1D_contDiff {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    ContDiff ℝ ∞ (mollifier1D ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases hhalf : ∃ k : ℤ, t = (k : ℝ) + 1 / 2
  · rcases hhalf with ⟨k, rfl⟩
    have hev : mollifier1D ε =ᶠ[𝓝 ((k : ℝ) + 1 / 2)] 0 := by
      filter_upwards [Metric.ball_mem_nhds ((k : ℝ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
        with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      dsimp only [mollifier1D, Pi.zero_apply]
      have hdist := abs_sub_round_ge_quarter hy
      have hge : 1 / 3 ≤ |(y - (round y : ℝ)) / ε| := by
        rw [abs_div, abs_of_pos hε.1, le_div_iff₀ hε.1]; linarith [hε.2]
      rw [bump1D_zero_of_le_abs hge, mul_zero]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · let k : ℤ := round t
    have hlt : |t - (k : ℝ)| < 1 / 2 := abs_sub_round_lt_half hhalf
    have hev : mollifier1D ε =ᶠ[𝓝 t] fun y => ε⁻¹ * bump1D ((y - (k : ℝ)) / ε) := by
      have hopen : IsOpen {y : ℝ | |y - (k : ℝ)| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact mollifier1D_eq_shift hy
    have hcd : ContDiff ℝ ∞ (fun y : ℝ => ε⁻¹ * bump1D ((y - (k : ℝ)) / ε)) :=
      contDiff_const.mul (bump1D_contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε))
    exact hcd.contDiffAt.congr_of_eventuallyEq hev

theorem mollifier1D_support {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) {t : ℝ}
    (ht : mollifier1D ε t ≠ 0) : ∃ k : ℤ, |t - (k : ℝ)| < ε / 2 := by
  dsimp only [mollifier1D] at ht
  have hb : bump1D ((t - (round t : ℝ)) / ε) ≠ 0 := right_ne_zero_of_mul ht
  have hlt := bump1D_support_bound hb
  rw [abs_div, abs_of_pos hε.1, div_lt_iff₀ hε.1] at hlt
  exact ⟨round t, by linarith⟩

theorem mollifier1D_integral_eq_one {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), mollifier1D ε t = 1 := by
  have hcongr : ∀ᵐ t : ℝ, t ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ) →
      mollifier1D ε t = ε⁻¹ * bump1D (t / ε) := by
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 / 2 : ℝ))]
      with t hne ht
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    have hlt : |t - ((0 : ℤ) : ℝ)| < 1 / 2 := by
      simp only [Int.cast_zero, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 hne⟩
    simpa using mollifier1D_eq_shift (ε := ε) hlt
  have hpos2 : (0 : ℝ) < 2 * ε := by linarith [hε.1]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y => bump1D y) hε.1.ne', smul_eq_mul,
    show (-1 / 2 : ℝ) / ε = -(1 / (2 * ε)) by ring,
    show (1 / 2 : ℝ) / ε = 1 / (2 * ε) by ring,
    bump1D_integral_eq_one_of_le (by rw [le_div_iff₀ hpos2]; linarith [hε.2])]
  field_simp [hε.1.ne']

theorem deriv_mollifier1D_eq_shift {ε : ℝ} {t : ℝ} {k : ℤ}
    (ht : |t - (k : ℝ)| < 1 / 2) :
    deriv (mollifier1D ε) t = ε⁻¹ * (ε⁻¹ * deriv bump1D ((t - (k : ℝ)) / ε)) := by
  have hopen : IsOpen {y : ℝ | |y - (k : ℝ)| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : mollifier1D ε =ᶠ[𝓝 t] fun y => ε⁻¹ * bump1D ((y - (k : ℝ)) / ε) := by
    filter_upwards [hopen.mem_nhds ht] with y hy
    exact mollifier1D_eq_shift hy
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun y : ℝ => (y - (k : ℝ)) / ε) ε⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (k : ℝ)).div_const ε
  have hb : HasDerivAt bump1D (deriv bump1D ((t - (k : ℝ)) / ε)) ((t - (k : ℝ)) / ε) :=
    (bump1D_contDiff.differentiable (by simp) _).hasDerivAt
  have hcomp := (hb.comp t hlin).const_mul ε⁻¹
  have hd : deriv (fun y : ℝ => ε⁻¹ * bump1D ((y - (k : ℝ)) / ε)) t =
      ε⁻¹ * (deriv bump1D ((t - (k : ℝ)) / ε) * ε⁻¹) := hcomp.deriv
  rw [hd]; ring

theorem deriv_mollifier1D_periodic (ε : ℝ) (t : ℝ) (k : ℤ) :
    deriv (mollifier1D ε) (t + (k : ℝ)) = deriv (mollifier1D ε) t := by
  have heq : (fun y => mollifier1D ε (y + (k : ℝ))) = mollifier1D ε :=
    funext fun y => mollifier1D_periodic ε y k
  have h := congrArg (fun f => deriv f t) heq
  rw [deriv_comp_add_const] at h
  exact h

theorem mollifier1D_deriv_L1_eq {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |deriv (mollifier1D ε) t| = bumpDerivL1 / ε := by
  have hcongr : ∀ᵐ t : ℝ, t ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ) →
      |deriv (mollifier1D ε) t| = ε⁻¹ * (ε⁻¹ * |deriv bump1D (t / ε)|) := by
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 / 2 : ℝ))]
      with t hne ht
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    have hlt : |t - ((0 : ℤ) : ℝ)| < 1 / 2 := by
      simp only [Int.cast_zero, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 hne⟩
    rw [deriv_mollifier1D_eq_shift hlt]
    simp only [Int.cast_zero, sub_zero, abs_mul, abs_inv, abs_of_pos hε.1]
  have hpos2 : (0 : ℝ) < 2 * ε := by linarith [hε.1]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y => |deriv bump1D y|) hε.1.ne', smul_eq_mul,
    show (-1 / 2 : ℝ) / ε = -(1 / (2 * ε)) by ring,
    show (1 / 2 : ℝ) / ε = 1 / (2 * ε) by ring,
    deriv_bump1D_L1_eq_of_le (by rw [le_div_iff₀ hpos2]; linarith [hε.2])]
  field_simp [hε.1.ne']

/-- 1D Fourier coefficient `c_m(ε) = ∫_{-1/2}^{1/2} ρ_ε(t) e^{-2π i m t} dt`. -/
def mollifier1DCoeff (ε : ℝ) (m : ℤ) : ℂ :=
  ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    (mollifier1D ε t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))

theorem mollifier1DCoeff_eq_unit (ε : ℝ) (m : ℤ) :
    mollifier1DCoeff ε m =
      ∫ t in (0 : ℝ)..1,
        (mollifier1D ε t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by
  let f : ℝ → ℂ := fun t =>
    (mollifier1D ε t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
  have hper : Function.Periodic f 1 := fun t => by
    dsimp only [f]
    have h1 : mollifier1D ε (t + 1) = mollifier1D ε t := by
      simpa using mollifier1D_periodic ε t 1
    rw [h1]; congr 1
    have heq : -(2 * Real.pi * Complex.I * (m : ℂ) * ((t + 1 : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := hper.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
  rw [show (-1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at h
  exact h

theorem mollifier1DCoeff_norm_le_one {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : ℤ) :
    ‖mollifier1DCoeff ε m‖ ≤ 1 := by
  calc ‖mollifier1DCoeff ε m‖
      ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖(mollifier1D ε t : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), mollifier1D ε t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
            ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollifier1D_nonneg hε.1 t),
          harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := mollifier1D_integral_eq_one hε

theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..θ, Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
      have h := (Complex.hasDerivAt_exp ((s : ℂ) * Complex.I)).comp s
        (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I))
      change HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * (1 * Complex.I)) s at h
      simpa [mul_comm] using h
    have hi : IntervalIntegrable
        (fun s : ℝ => Complex.I * Complex.exp ((s : ℂ) * Complex.I)) volume 0 θ :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp
  rw [h1]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
    (f := fun s : ℝ => Complex.I * Complex.exp ((s : ℂ) * Complex.I)) (C := (1 : ℝ)) fun s _ => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs, sub_zero] using hbd

theorem mollifier1DCoeff_sub_one_le {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : ℤ) :
    ‖mollifier1DCoeff ε m - 1‖ ≤ 2 * Real.pi * |(m : ℝ)| * ε := by
  have hcont : Continuous (mollifier1D ε) := (mollifier1D_contDiff hε).continuous
  have h1 : (1 : ℂ) = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (mollifier1D ε t : ℂ) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl]
    calc ((1 : ℝ) : ℂ)
        = ((∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), mollifier1D ε t : ℝ) : ℂ) := by
          rw [mollifier1D_integral_eq_one hε]
      _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (mollifier1D ε t : ℂ) :=
          (intervalIntegral.integral_ofReal).symm
  have hsub : mollifier1DCoeff ε m - 1 =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (mollifier1D ε t : ℂ) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) - 1) := by
    have hce : Continuous (fun t : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)
    have hi1 : IntervalIntegrable (fun t : ℝ => (mollifier1D ε t : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) volume (-1 / 2) (1 / 2) :=
      ((Complex.continuous_ofReal.comp hcont).mul hce).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => (mollifier1D ε t : ℂ)) volume (-1 / 2) (1 / 2) :=
      (Complex.continuous_ofReal.comp hcont).intervalIntegrable _ _
    calc mollifier1DCoeff ε m - 1
        = (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (mollifier1D ε t : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) -
          (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (mollifier1D ε t : ℂ)) := by
            rw [mollifier1DCoeff, ← h1]
      _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ((mollifier1D ε t : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) -
            (mollifier1D ε t : ℂ)) := (intervalIntegral.integral_sub hi1 hi2).symm
      _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (mollifier1D ε t : ℂ) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) - 1) := by
            congr 1; ext t; ring
  rw [hsub]
  have hcont_i : Continuous (fun t : ℝ =>
      ‖(mollifier1D ε t : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) - 1)‖) := by
    refine Continuous.norm ((Complex.continuous_ofReal.comp hcont).mul ?_)
    have hce : Continuous (fun t : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact hce.sub continuous_const
  calc ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (mollifier1D ε t : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) - 1)‖
      ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖(mollifier1D ε t : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (2 * Real.pi * |(m : ℝ)| * ε) * mollifier1D ε t := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcont_i.intervalIntegrable _ _)
          ((continuous_const.mul hcont).intervalIntegrable _ _) fun t ht => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollifier1D_nonneg hε.1 t)]
        by_cases h0 : mollifier1D ε t = 0
        · simp [h0]
        · have hsup : |t| < ε / 2 := by
            have hlt : |t - ((0 : ℤ) : ℝ)| < 1 / 2 := by
              simp only [Int.cast_zero, sub_zero]
              by_contra hge; push Not at hge
              have h1 : t = 1 / 2 ∨ t = -1 / 2 := by
                by_cases hp : 0 ≤ t
                · left; rw [abs_of_nonneg hp] at hge; linarith [ht.2]
                · right; rw [abs_of_neg (lt_of_not_ge hp)] at hge; linarith [ht.1]
              rcases h1 with rfl | rfl
              · exact h0 (by simpa using mollifier1D_zero_at_half hε 0)
              · exact h0 (by
                  rw [show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) + 1 / 2 by norm_num]
                  exact mollifier1D_zero_at_half hε (-1))
            have heq := mollifier1D_eq_shift (ε := ε) hlt
            rw [heq] at h0
            have hb := bump1D_support_bound (right_ne_zero_of_mul h0)
            simp only [Int.cast_zero, sub_zero, abs_div, abs_of_pos hε.1, div_lt_iff₀ hε.1] at hb
            linarith
          have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
              ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg]
          have he := norm_exp_ofReal_mul_I_sub_one_le (-2 * Real.pi * (m : ℝ) * t)
          have hbd : |-2 * Real.pi * (m : ℝ) * t| ≤ 2 * Real.pi * |(m : ℝ)| * ε := by
            rw [show -2 * Real.pi * (m : ℝ) * t = -(2 * Real.pi) * (m : ℝ) * t by ring,
              abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            calc 2 * Real.pi * |(m : ℝ)| * |t|
                ≤ 2 * Real.pi * |(m : ℝ)| * (ε / 2) :=
                  mul_le_mul_of_nonneg_left hsup.le (by positivity)
              _ ≤ 2 * Real.pi * |(m : ℝ)| * ε :=
                  mul_le_mul_of_nonneg_left (by linarith [hε.1]) (by positivity)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (he.trans hbd) (mollifier1D_nonneg hε.1 t)
    _ = 2 * Real.pi * |(m : ℝ)| * ε := by
        rw [intervalIntegral.integral_const_mul, mollifier1D_integral_eq_one hε, mul_one]

/-- Exact 1D integration-by-parts identity for the Fourier coefficient of `deriv (mollifier1D ε)`.
-/
theorem mollifier1D_deriv_fourier_coeff {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((deriv (mollifier1D ε) t : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
    ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * mollifier1DCoeff ε m := by
  have hcont_r : Continuous (mollifier1D ε) := (mollifier1D_contDiff hε).continuous
  have hcont_dr : Continuous (deriv (mollifier1D ε)) :=
    ((mollifier1D_contDiff hε).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv (by simp)
  let u : ℝ → ℂ := fun t => (mollifier1D ε t : ℂ)
  let v : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
  have hderiv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun y => u y * v y)
        (((deriv (mollifier1D ε) t : ℝ) : ℂ) * v t -
          ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * (u t * v t)) t := fun t _ => by
    have hu : HasDerivAt u ((deriv (mollifier1D ε) t : ℝ) : ℂ) t :=
      ((mollifier1D_contDiff hε).differentiable (by simp) t).hasDerivAt.ofReal_comp
    have hlin : HasDerivAt
        (fun y : ℝ => -(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)))
        (-((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) t := by
      have h1 := (((hasDerivAt_id t).ofReal_comp.const_mul
        (2 * Real.pi * Complex.I * (m : ℂ))).neg)
      have hfn : (-fun y : ℝ => 2 * Real.pi * Complex.I * (m : ℂ) * ((id y : ℝ) : ℂ)) =
          fun y : ℝ => -(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) := rfl
      have hval : -(2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) =
          -((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rwa [hfn, hval] at h1
    have hv : HasDerivAt v (-((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * v t) t := by
      have hce := hlin.cexp
      simpa [v, mul_comm] using hce
    convert hu.mul hv using 1; ring
  have hint1 : IntervalIntegrable (fun t => ((deriv (mollifier1D ε) t : ℝ) : ℂ) * v t)
      volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.comp hcont_dr).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => u t * v t) volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.comp hcont_r).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub (hint2.const_mul _))
  have hbdry : u (1 / 2) * v (1 / 2) - u (-1 / 2) * v (-1 / 2) = 0 := by
    have h01 : mollifier1D ε (1 / 2) = 0 := by simpa using mollifier1D_zero_at_half hε 0
    have h02 : mollifier1D ε (-1 / 2) = 0 := by
      rw [show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) + 1 / 2 by norm_num]
      exact mollifier1D_zero_at_half hε (-1)
    dsimp only [u]; rw [h01, h02]; simp
  rw [hbdry, intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  exact eq_of_sub_eq_zero hftc

theorem mollifier1DCoeff_freq_bound {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 2) (m : ℤ) :
    |2 * Real.pi * (m : ℝ)| * ‖mollifier1DCoeff ε m‖ ≤ bumpDerivL1 / ε := by
  calc |2 * Real.pi * (m : ℝ)| * ‖mollifier1DCoeff ε m‖
      = ‖((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * mollifier1DCoeff ε m‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((deriv (mollifier1D ε) t : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))‖ := by
        rw [mollifier1D_deriv_fourier_coeff hε m]
    _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖((deriv (mollifier1D ε) t : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |deriv (mollifier1D ε) t| := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
            ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, harg,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = bumpDerivL1 / ε := mollifier1D_deriv_L1_eq hε

/-! ### Part 2: Smooth periodic partition of unity on `𝕋ⁿ` -/

/-- 1D smooth bump supported in `(-3/(4N), 3/(4N))` and equal to `1` on `[-1/(2N), 1/(2N)]`. -/
def pouBump1D (N : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (3 - 4 * (N : ℝ) * s) * Real.smoothTransition (3 + 4 * (N : ℝ) * s)

theorem pouBump1D_contDiff (N : ℕ) : ContDiff ℝ ∞ (pouBump1D N) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem pouBump1D_zero_of_dist {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : 3 / (4 * (N : ℝ)) ≤ |s|) : pouBump1D N s = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos4 : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  dsimp only [pouBump1D]
  rcases le_abs.mp hs with hpos | hneg
  · have hm : 3 ≤ 4 * (N : ℝ) * s := by
      have := (div_le_iff₀ hpos4).mp hpos; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * (N : ℝ) * s) (by linarith), zero_mul]
  · have hm : 3 ≤ 4 * (N : ℝ) * (-s) := by
      have := (div_le_iff₀ hpos4).mp hneg; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 3 + 4 * (N : ℝ) * s) (by linarith), mul_zero]

theorem pouBump1D_support_bound {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : pouBump1D N s ≠ 0) : |s| < 3 / (4 * (N : ℝ)) := by
  by_contra hge; push Not at hge
  exact hs (pouBump1D_zero_of_dist hN hge)

theorem pouBump1D_one_of_abs_le {N : ℕ} (hN : 3 ≤ N) {s : ℝ}
    (hs : |s| ≤ 1 / (2 * (N : ℝ))) : pouBump1D N s = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpos2 : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  rcases abs_le.mp hs with ⟨h1, h2⟩
  have hl : -1 ≤ 2 * (N : ℝ) * s := by
    have := (le_div_iff₀ hpos2).mp (by linarith : -s ≤ 1 / (2 * (N : ℝ))); linarith
  have hr : 2 * (N : ℝ) * s ≤ 1 := by
    have := (le_div_iff₀ hpos2).mp h2; linarith
  dsimp only [pouBump1D]
  rw [Real.smoothTransition.one_of_one_le (x := 3 - 4 * (N : ℝ) * s) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 3 + 4 * (N : ℝ) * s) (by linarith), mul_one]

/-- Unnormalized `ℤ`-periodic 1D bump centered at `α / N + ℤ`. -/
def pouRaw1D (N : ℕ) (α : Fin N) (t : ℝ) : ℝ :=
  let s := t - (α.1 : ℝ) / (N : ℝ)
  pouBump1D N (s - (round s : ℝ))

theorem pouRaw1D_periodic (N : ℕ) (α : Fin N) (t : ℝ) (k : ℤ) :
    pouRaw1D N α (t + (k : ℝ)) = pouRaw1D N α t := by
  dsimp only [pouRaw1D]
  have hs : t + (k : ℝ) - (α.1 : ℝ) / (N : ℝ) = (t - (α.1 : ℝ) / (N : ℝ)) + (k : ℝ) := by ring
  rw [hs]
  have hr : round ((t - (α.1 : ℝ) / (N : ℝ)) + (k : ℝ)) = round (t - (α.1 : ℝ) / (N : ℝ)) + k := by
    rw [round_eq, round_eq, add_assoc, add_comm (k : ℝ) (1 / 2 : ℝ), ← add_assoc,
      Int.floor_add_intCast]
  rw [hr, Int.cast_add]; ring_nf

theorem pouRaw1D_contDiff (N : ℕ) (hN : 3 ≤ N) (α : Fin N) :
    ContDiff ℝ ∞ (pouRaw1D N α) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hshift : ContDiff ℝ ∞ (fun s : ℝ => pouBump1D N (s - (round s : ℝ))) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hhalf : ∃ k : ℤ, s = (k : ℝ) + 1 / 2
    · rcases hhalf with ⟨k, rfl⟩
      have hev : (fun y : ℝ => pouBump1D N (y - (round y : ℝ))) =ᶠ[𝓝 ((k : ℝ) + 1 / 2)] 0 := by
        filter_upwards [Metric.ball_mem_nhds ((k : ℝ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)]
          with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hdist := abs_sub_round_ge_quarter hy
        have hge : 3 / (4 * (N : ℝ)) ≤ |y - (round y : ℝ)| := by
          have hq : 3 / (4 * (N : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        exact pouBump1D_zero_of_dist hN hge
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · let k : ℤ := round s
      have hlt : |s - (k : ℝ)| < 1 / 2 := abs_sub_round_lt_half hhalf
      have hopen : IsOpen {y : ℝ | |y - (k : ℝ)| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hev : (fun y : ℝ => pouBump1D N (y - (round y : ℝ))) =ᶠ[𝓝 s]
          fun y => pouBump1D N (y - (k : ℝ)) := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        have hfl : ⌊y + 1 / 2⌋ = k := Int.floor_eq_iff.mpr
          ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩
        simp only [round_eq, hfl]
      exact ((pouBump1D_contDiff N).comp (contDiff_id.sub contDiff_const)).contDiffAt
        |>.congr_of_eventuallyEq hev
  exact hshift.comp (contDiff_id.sub contDiff_const)

theorem pouRaw1D_support {N : ℕ} (hN : 3 ≤ N) (α : Fin N) {t : ℝ}
    (ht : pouRaw1D N α t ≠ 0) :
    ∃ k : ℤ, |t - ((α.1 : ℝ) / (N : ℝ) + (k : ℝ))| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  dsimp only [pouRaw1D] at ht
  have hm := pouBump1D_support_bound hN ht
  refine ⟨round (t - (α.1 : ℝ) / (N : ℝ)), ?_⟩
  have hq : 3 / (4 * (N : ℝ)) < 1 / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hNpos]; linarith
  have heq : t - ((α.1 : ℝ) / (N : ℝ) + (round (t - (α.1 : ℝ) / (N : ℝ)) : ℝ)) =
      (t - (α.1 : ℝ) / (N : ℝ)) - (round (t - (α.1 : ℝ) / (N : ℝ)) : ℝ) := by ring
  rw [heq]
  exact hm.trans hq

/-- Sum of squares `∑ α, (pouRaw1D N α t)^2 ≥ 1` everywhere. -/
def pouSum1D (N : ℕ) (t : ℝ) : ℝ :=
  ∑ α : Fin N, (pouRaw1D N α t) ^ 2

theorem pouSum1D_ge_one (N : ℕ) (hN : 3 ≤ N) (t : ℝ) : 1 ≤ pouSum1D N t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let r : ℤ := round ((N : ℝ) * t)
  let aNat : ℕ := (r % (N : ℤ)).toNat
  have ha_lt : aNat < N := by
    have hnn : 0 ≤ r % (N : ℤ) := Int.emod_nonneg r (by omega)
    have hlt : r % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos r (by omega)
    omega
  let α : Fin N := ⟨aNat, ha_lt⟩
  let q : ℤ := r / (N : ℤ)
  have hr_eq : (r : ℝ) = (α.1 : ℝ) + (q : ℝ) * (N : ℝ) := by
    have hdiv : r = r % (N : ℤ) + (r / (N : ℤ)) * (N : ℤ) := by
      have h := Int.emod_add_mul_ediv r (N : ℤ); linarith
    have hnn : 0 ≤ r % (N : ℤ) := Int.emod_nonneg r (by omega)
    have hcast : (α.1 : ℤ) = r % (N : ℤ) := Int.toNat_of_nonneg hnn
    have : (r : ℝ) = ((r % (N : ℤ) : ℤ) : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hdiv
    rw [← hcast] at this; simpa using this
  have hdist : |t - ((α.1 : ℝ) / (N : ℝ) + (q : ℝ))| ≤ 1 / (2 * (N : ℝ)) := by
    have hfl : (r : ℝ) ≤ (N : ℝ) * t + 1 / 2 := by
      dsimp only [r]; rw [round_eq]; exact Int.floor_le _
    have hfl' : (N : ℝ) * t + 1 / 2 < (r : ℝ) + 1 := by
      dsimp only [r]; rw [round_eq]; exact Int.lt_floor_add_one _
    have hbd : |(N : ℝ) * t - (r : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have heq : t - ((α.1 : ℝ) / (N : ℝ) + (q : ℝ)) = ((N : ℝ) * t - (r : ℝ)) / (N : ℝ) := by
      rw [hr_eq]; field_simp [hNpos.ne']
    rw [heq, abs_div, abs_of_pos hNpos, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hfl_q : round (t - (α.1 : ℝ) / (N : ℝ)) = q := by
    have hlt : 1 / (2 * (N : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have habs := abs_lt.mp (lt_of_le_of_lt hdist hlt)
    rw [round_eq]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hone : pouRaw1D N α t = 1 := by
    dsimp only [pouRaw1D]
    rw [hfl_q]
    have heq : t - (α.1 : ℝ) / (N : ℝ) - (q : ℝ) = t - ((α.1 : ℝ) / (N : ℝ) + (q : ℝ)) := by ring
    rw [heq]
    exact pouBump1D_one_of_abs_le hN hdist
  have hle : (pouRaw1D N α t) ^ 2 ≤ pouSum1D N t :=
    Finset.single_le_sum (fun b _ => sq_nonneg (pouRaw1D N b t)) (Finset.mem_univ α)
  rw [hone, one_pow] at hle
  exact hle

/-- Normalized 1D smooth periodic quadratic partition of unity. -/
def pouFun1D (N : ℕ) (α : Fin N) (t : ℝ) : ℝ :=
  pouRaw1D N α t / Real.sqrt (pouSum1D N t)

theorem pouFun1D_contDiff (N : ℕ) (hN : 3 ≤ N) (α : Fin N) :
    ContDiff ℝ ∞ (pouFun1D N α) := by
  have hsum_cd : ContDiff ℝ ∞ (pouSum1D N) :=
    contDiff_finset_sum Finset.univ fun b _ => (pouRaw1D_contDiff N hN b).pow 2
  have hsqrt_cd : ContDiff ℝ ∞ (fun t => Real.sqrt (pouSum1D N t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hpos : pouSum1D N t ≠ 0 := (lt_of_lt_of_le zero_lt_one (pouSum1D_ge_one N hN t)).ne'
    exact (Real.contDiffAt_sqrt hpos).comp t hsum_cd.contDiffAt
  exact (pouRaw1D_contDiff N hN α).div hsqrt_cd fun t =>
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (pouSum1D_ge_one N hN t))).ne'

theorem pouFun1D_periodic (N : ℕ) (α : Fin N) (t : ℝ) (k : ℤ) :
    pouFun1D N α (t + (k : ℝ)) = pouFun1D N α t := by
  dsimp only [pouFun1D, pouSum1D]
  simp_rw [pouRaw1D_periodic]

theorem pouFun1D_sum_sq (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    ∑ α : Fin N, (pouFun1D N α t) ^ 2 = 1 := by
  have hpos : 0 < pouSum1D N t := lt_of_lt_of_le zero_lt_one (pouSum1D_ge_one N hN t)
  simp_rw [pouFun1D, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Tensor-product smooth periodic quadratic partition of unity on `𝕋ⁿ` (`3 ≤ N`). -/
def pou (n N : ℕ) (hN : 3 ≤ N) (α : Fin n → Fin N) : SmoothPeriodic n where
  toFun x := ∏ i : Fin n, pouFun1D N (α i) (x i)
  smooth := contDiff_finset_prod Finset.univ fun i _ =>
    (pouFun1D_contDiff N hN (α i)).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  periodic x k := Finset.prod_congr rfl fun i _ => pouFun1D_periodic N (α i) (x i) (k i)

theorem pou_sum_sq (n N : ℕ) (hN : 3 ≤ N) (x : Fin n → ℝ) :
    ∑ α : Fin n → Fin N, (pou n N hN α x) ^ 2 = 1 := by
  have hprod : ∑ α : Fin n → Fin N, (∏ i : Fin n, pouFun1D N (α i) (x i)) ^ 2 =
      ∏ i : Fin n, ∑ a : Fin N, (pouFun1D N a (x i)) ^ 2 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_pow]
  calc ∑ α : Fin n → Fin N, (pou n N hN α x) ^ 2
      = ∑ α : Fin n → Fin N, (∏ i : Fin n, pouFun1D N (α i) (x i)) ^ 2 := rfl
    _ = ∏ i : Fin n, ∑ a : Fin N, (pouFun1D N a (x i)) ^ 2 := hprod
    _ = ∏ _i : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun i _ => pouFun1D_sum_sq N hN (x i)
    _ = 1 := Finset.prod_const_one

theorem pou_support_coord (n N : ℕ) (hN : 3 ≤ N) (α : Fin n → Fin N) {x : Fin n → ℝ}
    (hx : pou n N hN α x ≠ 0) (i : Fin n) :
    ∃ k : ℤ, |x i - ((α i).1 : ℝ) / (N : ℝ) - (k : ℝ)| < 1 / (N : ℝ) := by
  have hi : pouFun1D N (α i) (x i) ≠ 0 := by
    intro h0; apply hx
    exact Finset.prod_eq_zero (f := fun j : Fin n => pouFun1D N (α j) (x j)) (Finset.mem_univ i) h0
  have hraw : pouRaw1D N (α i) (x i) ≠ 0 := fun h0 => hi (by simp [pouFun1D, h0])
  obtain ⟨k, hk⟩ := pouRaw1D_support hN (α i) hraw
  exact ⟨k, by rwa [sub_sub]⟩

end BotgeAnalysis2Lean.Curved
