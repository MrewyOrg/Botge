/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.Sobolev
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Sobolev embedding, smooth intersection, and multiplier algebra (Theorem 2.2)

Builds the analytic toolkit on `𝕋ⁿ` atop `BotgeAnalysis2Lean.Flat.Sobolev`:

* `summable_freqBracketSq_rpow`: `∑_{m ∈ ℤⁿ} (1 + (2π)² |m|²)^{-α} < ∞` for `α > n / 2`.
* `IsPeriodicZ`, `SmoothPeriodic n`: `ℤⁿ`-periodic `C^∞` functions on `ℝⁿ`.
* `torusChar n m`: smooth periodic character `x ↦ exp(2π i ⟨m, x⟩)` with exact iterated
  Fréchet derivative norm bound `‖D^k e_m(x)‖ ≤ (2π √n)^k (1 + (2π)² |m|²)^{k/2}`.
* `sobolevEval n s u`: Fourier-series evaluation `H^s(𝕋ⁿ) → C^r(𝕋ⁿ)` for `s > r + n / 2`
  with uniform `C^r` norm bound, Fourier uniqueness, and `∂_j` intertwining.
* `smoothPeriodicEquivAllSobolev`: canonical linear equivalence `SmoothPeriodic n ≃ₗ[ℝ] ⋂_s H^s`.
* Multiplier operators: `L^∞` on `H^0`, periodic `Lipschitz` (`W^{1,∞}`) on `H^1` via
  `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, and `SmoothPeriodic` on
  `H^k` for every `k : ℕ` (with `W^{k,∞} · H^k ⊂ H^k` induction and Leibniz rule).
* `thm_sobolev_embedding_rellich_multiplier`: capstone bundle for Theorem 2.2.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ComplexConjugate ContDiff ENNReal BigOperators
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Flat

/-! ### Summability of negative powers of the Sobolev bracket -/

/-- One-dimensional summability `∑_{k ∈ ℤ} (1 + k²)^{-δ} < ∞` for `δ > 1 / 2`. -/
theorem summable_one_add_sq_int_rpow {δ : ℝ} (hδ : 1 / 2 < δ) :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-δ)) := by
  have hnat : Summable (fun m : ℕ => (1 + (m : ℝ) ^ 2) ^ (-δ)) := by
    have hp : Summable (fun m : ℕ => ((m : ℝ) ^ (2 * δ))⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * δ)
      exact h
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((summable_nat_add_iff 1).mpr hp)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((m + 1 : ℕ) : ℝ) ^ 2 := by linarith
    calc (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ^ (-δ)
        ≤ (((m + 1 : ℕ) : ℝ) ^ 2) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = ((m + 1 : ℕ) : ℝ) ^ (-(2 * δ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      _ = (((m + 1 : ℕ) : ℝ) ^ (2 * δ))⁻¹ := Real.rpow_neg hpos.le _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun m => ?_
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq]

/-- Product-weight summability over `ℤⁿ` for `δ > 1 / 2`. -/
theorem summable_prod_int_rpow (n : ℕ) {δ : ℝ} (hδ : 1 / 2 < δ) :
    Summable (fun m : Freq n => ∏ j : Fin n, (1 + (m j : ℝ) ^ 2) ^ (-δ)) := by
  induction n with
  | zero =>
    exact Summable.of_finite
  | succ k ih =>
    have h1 := summable_one_add_sq_int_rpow hδ
    let e : ℤ × Freq k ≃ Freq (k + 1) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    have hprod : Summable (fun p : ℤ × Freq k =>
        (1 + (p.1 : ℝ) ^ 2) ^ (-δ) * ∏ j : Fin k, (1 + (p.2 j : ℝ) ^ 2) ^ (-δ)) :=
      h1.mul_of_nonneg ih (fun _ => by positivity)
        (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    rw [← e.summable_iff]
    refine hprod.congr fun p => ?_
    change (1 + (p.1 : ℝ) ^ 2) ^ (-δ) * ∏ j : Fin k, (1 + (p.2 j : ℝ) ^ 2) ^ (-δ) =
      ∏ j : Fin (k + 1), (1 + ((Fin.cons (α := fun _ => ℤ) p.1 p.2 j : ℤ) : ℝ) ^ 2) ^ (-δ)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Sobolev summability on `ℤⁿ`**: `∑_m (1 + (2π)² |m|²)^{-α} < ∞` for all `α > n / 2`. -/
theorem summable_freqBracketSq_rpow {n : ℕ} {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    Summable (fun m : Freq n => (freqBracketSq m) ^ (-α)) := by
  by_cases hn : n = 0
  · subst hn; exact Summable.of_finite
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hδ : 1 / 2 < α / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; linarith
    refine Summable.of_nonneg_of_le
      (fun m => Real.rpow_nonneg (freqBracketSq_pos m).le _) (fun m => ?_)
      (summable_prod_int_rpow n hδ)
    have hbase : 1 + freqNormSq m ≤ freqBracketSq m := by
      unfold freqBracketSq
      have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [Real.pi_gt_three]
      nlinarith [freqNormSq_nonneg m]
    have hprod_le : ∏ j : Fin n, (1 + (m j : ℝ) ^ 2) ≤ (1 + freqNormSq m) ^ n := by
      calc ∏ j : Fin n, (1 + (m j : ℝ) ^ 2)
          ≤ ∏ _j : Fin n, (1 + freqNormSq m) := by
            gcongr with j _
            have hle : (m j : ℝ) ^ 2 ≤ freqNormSq m :=
              Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            linarith
        _ = (1 + freqNormSq m) ^ n := by simp
    have hpow_le : (freqBracketSq m) ^ (-α) ≤ (1 + freqNormSq m) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [freqNormSq_nonneg m]) hbase (by linarith)
    have hα_pos : 0 < α := lt_trans (by positivity) hα
    have hprod_rpow : ∀ (S : Finset (Fin n)),
        (∏ j ∈ S, (1 + (m j : ℝ) ^ 2)) ^ (-(α / (n : ℝ))) =
          ∏ j ∈ S, (1 + (m j : ℝ) ^ 2) ^ (-(α / (n : ℝ))) := fun S => by
      induction S using Finset.induction with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ => by positivity), ih]
    calc (freqBracketSq m) ^ (-α)
        ≤ (1 + freqNormSq m) ^ (-α) := hpow_le
      _ = ((1 + freqNormSq m) ^ n) ^ (-(α / (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [freqNormSq_nonneg m])]
          congr 1; field_simp [hn_pos.ne']
      _ ≤ (∏ j : Fin n, (1 + (m j : ℝ) ^ 2)) ^ (-(α / (n : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos
            (Finset.prod_pos fun _ _ => by positivity) hprod_le
            (neg_nonpos.mpr (div_pos hα_pos hn_pos).le)
      _ = ∏ j : Fin n, (1 + (m j : ℝ) ^ 2) ^ (-(α / (n : ℝ))) := hprod_rpow Finset.univ

/-- Cauchy–Schwarz `ℓ¹` bound on weighted Fourier coefficients for `s > r + n / 2`. -/
theorem summable_weight_mul_coeff {n : ℕ} {s r : ℝ} (hs : r + (n : ℝ) / 2 < s)
    (u : SobolevScalar n s) :
    Summable (fun m : Freq n => sobolevWeight r m * ‖u.coeff m‖) := by
  have hwt := summable_freqBracketSq_rpow (n := n) (α := s - r) (by linarith)
  have hu := SobolevScalar.summable_weighted_norm_sq u
  have hdom : Summable (fun m : Freq n =>
      ((freqBracketSq m) ^ (-(s - r)) + (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) / 2) :=
    (hwt.add hu).div_const 2
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (sobolevWeight_pos r m).le (norm_nonneg _)) (fun m => ?_) hdom
  have hsplit : sobolevWeight r m * ‖u.coeff m‖ =
      sobolevWeight (-(s - r)) m * (sobolevWeight s m * ‖u.coeff m‖) := by
    rw [← mul_assoc, ← sobolevWeight_add]; congr 2; ring
  have hsq : (sobolevWeight (-(s - r)) m) ^ 2 = (freqBracketSq m) ^ (-(s - r)) := by
    rw [sobolevWeight_sq]
  rw [hsplit, ← hsq]
  nlinarith [sq_nonneg (sobolevWeight (-(s - r)) m - sobolevWeight s m * ‖u.coeff m‖)]

/-- Explicit `ℓ¹` norm bound `∑_m w_r(m) ‖u_m‖ ≤ √(∑_m ⟨m⟩^{-(s-r)}) * ‖u‖_{H^s}`. -/
theorem tsum_weight_mul_coeff_le {n : ℕ} {s r : ℝ} (hs : r + (n : ℝ) / 2 < s)
    (u : SobolevScalar n s) :
    ∑' m : Freq n, sobolevWeight r m * ‖u.coeff m‖ ≤
      Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-(s - r))) * ‖u‖ := by
  set S : ℝ := ∑' m : Freq n, (freqBracketSq m) ^ (-(s - r))
  have hS_nn : 0 ≤ S := tsum_nonneg fun m => Real.rpow_nonneg (freqBracketSq_pos m).le _
  have hwt := summable_freqBracketSq_rpow (n := n) (α := s - r) (by linarith)
  have hu := SobolevScalar.summable_weighted_norm_sq u
  have hlhs := summable_weight_mul_coeff hs u
  by_cases hu0 : ‖u‖ = 0
  · have hzero : u = 0 := norm_eq_zero.mp hu0
    subst hzero
    simp
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hS_pos : 0 < S := lt_of_lt_of_le
      (Real.rpow_pos_of_pos (freqBracketSq_pos (0 : Freq n)) _)
      (hwt.le_tsum (0 : Freq n) fun m _ => Real.rpow_nonneg (freqBracketSq_pos m).le _)
    set t : ℝ := Real.sqrt S / ‖u‖
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hS_pos) hu_pos
    have hpw : ∀ m : Freq n,
        sobolevWeight r m * ‖u.coeff m‖ ≤
          ((freqBracketSq m) ^ (-(s - r)) / t +
            t * ((sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2)) / 2 := by
      intro m
      have hsplit : sobolevWeight r m * ‖u.coeff m‖ =
          sobolevWeight (-(s - r)) m * (sobolevWeight s m * ‖u.coeff m‖) := by
        rw [← mul_assoc, ← sobolevWeight_add]; congr 2; ring
      have hsq : (sobolevWeight (-(s - r)) m) ^ 2 = (freqBracketSq m) ^ (-(s - r)) :=
        sobolevWeight_sq _ _
      rw [hsplit, ← hsq]
      set a : ℝ := sobolevWeight (-(s - r)) m
      set b : ℝ := sobolevWeight s m * ‖u.coeff m‖
      have h1 : 0 ≤ (a - t * b) ^ 2 := sq_nonneg _
      have h2 : 2 * a * b ≤ a ^ 2 / t + t * b ^ 2 := by
        have h3 : (a - t * b) ^ 2 / t = a ^ 2 / t - 2 * a * b + t * b ^ 2 := by
          field_simp [ht_pos.ne']; ring
        have h4 : 0 ≤ (a - t * b) ^ 2 / t := div_nonneg h1 ht_pos.le
        linarith
      have h5 : a * b ≤ (a ^ 2 / t + t * b ^ 2) / 2 := by linarith
      dsimp only [a, b] at h5
      rw [mul_pow] at h5
      exact h5
    have hts := Summable.tsum_le_tsum hpw hlhs (((hwt.div_const t).add (hu.mul_left t)).div_const 2)
    rw [tsum_div_const, Summable.tsum_add (hwt.div_const t) (hu.mul_left t),
      tsum_div_const, tsum_mul_left, ← SobolevScalar.norm_sq_eq_tsum] at hts
    have hsimp : (S / t + t * ‖u‖ ^ 2) / 2 = Real.sqrt S * ‖u‖ := by
      have hsqrt_sq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
      dsimp only [t]
      field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
      linarith
    linarith

/-- Specialization of `summable_weight_mul_coeff` at `r = 0`. -/
theorem summable_norm_coeff {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) (u : SobolevScalar n s) :
    Summable (fun m : Freq n => ‖u.coeff m‖) := by
  simpa only [sobolevWeight_zero, one_mul] using
    summable_weight_mul_coeff (r := 0) (by linarith) u

/-- Specialization of `tsum_weight_mul_coeff_le` at `r = 0`. -/
theorem tsum_norm_coeff_le {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) (u : SobolevScalar n s) :
    ∑' m : Freq n, ‖u.coeff m‖ ≤
      Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-s)) * ‖u‖ := by
  simpa only [sobolevWeight_zero, one_mul, sub_zero] using
    tsum_weight_mul_coeff_le (r := 0) (by linarith) u

/-! ### Smooth `ℤⁿ`-periodic functions and Fourier characters -/

/-- `ℤⁿ`-periodicity of a function on `ℝⁿ`. -/
def IsPeriodicZ {n : ℕ} {α : Type*} (f : (Fin n → ℝ) → α) : Prop :=
  ∀ (x : Fin n → ℝ) (k : Freq n), f (x + fun i => (k i : ℝ)) = f x

/-- Unit cube `[0, 1]^n ⊂ ℝⁿ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) 1

/-- Space of real-valued smooth `ℤⁿ`-periodic functions `C^∞(𝕋ⁿ)`. -/
@[ext]
structure SmoothPeriodic (n : ℕ) where
  /-- Underlying function on `ℝⁿ`. -/
  toFun : (Fin n → ℝ) → ℝ
  /-- Smoothness (`C^∞`). -/
  smooth : ContDiff ℝ (∞ : ℕ∞ω) toFun
  /-- `ℤⁿ`-periodicity. -/
  periodic : IsPeriodicZ toFun

namespace SmoothPeriodic

instance (n : ℕ) : CoeFun (SmoothPeriodic n) (fun _ => (Fin n → ℝ) → ℝ) := ⟨SmoothPeriodic.toFun⟩

instance (n : ℕ) : Zero (SmoothPeriodic n) := ⟨⟨0, contDiff_const, fun _ _ => rfl⟩⟩
instance (n : ℕ) : One (SmoothPeriodic n) := ⟨⟨1, contDiff_const, fun _ _ => rfl⟩⟩
instance (n : ℕ) : Add (SmoothPeriodic n) := ⟨fun f g => ⟨f.toFun + g.toFun, f.smooth.add g.smooth,
  fun x k => by simp only [Pi.add_apply, f.periodic x k, g.periodic x k]⟩⟩
instance (n : ℕ) : Neg (SmoothPeriodic n) := ⟨fun f => ⟨-f.toFun, f.smooth.neg,
  fun x k => by simp only [Pi.neg_apply, f.periodic x k]⟩⟩
instance (n : ℕ) : Sub (SmoothPeriodic n) := ⟨fun f g => ⟨f.toFun - g.toFun, f.smooth.sub g.smooth,
  fun x k => by simp only [Pi.sub_apply, f.periodic x k, g.periodic x k]⟩⟩
instance (n : ℕ) : SMul ℝ (SmoothPeriodic n) := ⟨fun r f => ⟨r • f.toFun,
  contDiff_const.smul f.smooth, fun x k => by simp only [Pi.smul_apply, f.periodic x k]⟩⟩
instance (n : ℕ) : Mul (SmoothPeriodic n) := ⟨fun f g => ⟨f.toFun * g.toFun, f.smooth.mul g.smooth,
  fun x k => by simp only [Pi.mul_apply, f.periodic x k, g.periodic x k]⟩⟩

instance (n : ℕ) : AddCommGroup (SmoothPeriodic n) where
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext x; exact sub_eq_add_neg _ _

instance (n : ℕ) : Module ℝ (SmoothPeriodic n) where
  one_smul f := by ext x; exact one_smul ℝ (f.toFun x)
  mul_smul r s f := by ext x; exact mul_smul r s (f.toFun x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r f g := by ext x; exact smul_add r (f.toFun x) (g.toFun x)
  add_smul r s f := by ext x; exact add_smul r s (f.toFun x)
  zero_smul f := by ext x; exact zero_smul ℝ (f.toFun x)

@[simp] theorem zero_apply {n : ℕ} (x : Fin n → ℝ) : (0 : SmoothPeriodic n) x = 0 := rfl
@[simp] theorem add_apply {n : ℕ} (f g : SmoothPeriodic n) (x : Fin n → ℝ) :
    (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply {n : ℕ} (f : SmoothPeriodic n) (x : Fin n → ℝ) :
    (-f) x = -f x := rfl
@[simp] theorem sub_apply {n : ℕ} (f g : SmoothPeriodic n) (x : Fin n → ℝ) :
    (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply {n : ℕ} (r : ℝ) (f : SmoothPeriodic n) (x : Fin n → ℝ) :
    (r • f) x = r * f x := rfl
@[simp] theorem mul_apply {n : ℕ} (f g : SmoothPeriodic n) (x : Fin n → ℝ) :
    (f * g) x = f x * g x := rfl
@[simp] theorem one_apply {n : ℕ} (x : Fin n → ℝ) : (1 : SmoothPeriodic n) x = 1 := rfl

/-- Partial derivative `∂_j` on `SmoothPeriodic n`. -/
def partialDeriv (n : ℕ) (j : Fin n) (f : SmoothPeriodic n) : SmoothPeriodic n where
  toFun x := fderiv ℝ f.toFun x (Pi.single j 1)
  smooth := by
    have hfd : ContDiff ℝ (∞ : ℕ∞ω) (fun x => fderiv ℝ f.toFun x) :=
      f.smooth.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp hfd
  periodic x k := by
    have hshift : (fun y => f.toFun (y + fun i => (k i : ℝ))) = f.toFun :=
      funext fun y => f.periodic y k
    have h := congrArg (fun g => fderiv ℝ g x (Pi.single j 1)) hshift
    rw [fderiv_comp_add_right] at h
    exact h

@[simp]
theorem partialDeriv_apply (n : ℕ) (j : Fin n) (f : SmoothPeriodic n) (x : Fin n → ℝ) :
    partialDeriv n j f x = fderiv ℝ f.toFun x (Pi.single j 1) := rfl

/-- Continuity of a smooth periodic function. -/
theorem continuous {n : ℕ} (f : SmoothPeriodic n) : Continuous f.toFun :=
  f.smooth.continuous

/-- Every smooth periodic function is bounded on `ℝⁿ`. -/
theorem exists_bound {n : ℕ} (f : SmoothPeriodic n) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hK_cpt : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  let k : Freq n := fun i => ⌊x i⌋
  have hper : f x = f (x + fun i => ((-k i : ℤ) : ℝ)) := (f.periodic x (-k)).symm
  have hmem : (x + fun i => ((-k i : ℤ) : ℝ)) ∈ K := by
    intro i _
    simp only [Pi.add_apply, Int.cast_neg, k]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  rw [hper]
  exact (hM _ hmem).trans (le_max_left _ _)

/-- Iterated partial derivative `∂_j^p` on `SmoothPeriodic n`. -/
def iterPartialDeriv (n : ℕ) (j : Fin n) : ℕ → SmoothPeriodic n → SmoothPeriodic n
  | 0, f => f
  | p + 1, f => partialDeriv n j (iterPartialDeriv n j p f)

end SmoothPeriodic

/-- Continuous linear map `x ↦ ∑_j (2π i m_j) x_j` from `ℝⁿ` to `ℂ`. -/
def torusCharLin (n : ℕ) (m : Freq n) : (Fin n → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        ∑ j : Fin n, ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (x j : ℂ)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Complex.ofReal_add]; ring
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }

@[simp]
theorem torusCharLin_apply (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    torusCharLin n m x =
      ∑ j : Fin n, ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (x j : ℂ) := rfl

theorem torusCharLin_neg (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    torusCharLin n (-m) x = -torusCharLin n m x := by
  simp only [torusCharLin_apply, Pi.neg_apply, Int.cast_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem torusCharLin_add_freq (n : ℕ) (m k : Freq n) (x : Fin n → ℝ) :
    torusCharLin n m (x + fun i => (k i : ℝ)) =
      torusCharLin n m x +
        ((∑ j : Fin n, m j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  simp only [torusCharLin_apply, Pi.add_apply, Complex.ofReal_add, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- Operator norm bound `‖torusCharLin n m‖ ≤ 2π √n · sobolevWeight 1 m`. -/
theorem norm_torusCharLin_le (n : ℕ) (m : Freq n) :
    ‖torusCharLin n m‖ ≤ 2 * Real.pi * Real.sqrt (n : ℝ) * sobolevWeight 1 m := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (sobolevWeight_pos 1 m).le) fun x => ?_
  calc ‖torusCharLin n m x‖
      ≤ ∑ j : Fin n, ‖((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (x j : ℂ)‖ := by
        rw [torusCharLin_apply]; exact norm_sum_le _ _
    _ = ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) * |x j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (by positivity)
    _ = 2 * Real.pi * (∑ j : Fin n, |(m j : ℝ)|) * ‖x‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 2 * Real.pi * (Real.sqrt (n : ℝ) * Real.sqrt (freqNormSq m)) * ‖x‖ := by
        have hcs : ∑ j : Fin n, |(m j : ℝ)| ≤ Real.sqrt (n : ℝ) * Real.sqrt (freqNormSq m) := by
          have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
            (fun _ => (1 : ℝ)) (fun j => |(m j : ℝ)|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, sq_abs] at h
          exact h
        have h1 : 0 ≤ 2 * Real.pi := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs h1) (norm_nonneg x)
    _ ≤ 2 * Real.pi * Real.sqrt (n : ℝ) * sobolevWeight 1 m * ‖x‖ := by
        have hle : 2 * Real.pi * Real.sqrt (freqNormSq m) ≤ sobolevWeight 1 m := by
          have hsq : (2 * Real.pi * Real.sqrt (freqNormSq m)) ^ 2 ≤ (sobolevWeight 1 m) ^ 2 := by
            rw [sobolevWeight_one_sq, freqBracketSq, mul_pow,
              Real.sq_sqrt (freqNormSq_nonneg m)]
            linarith
          nlinarith [sobolevWeight_pos 1 m,
            mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (Real.sqrt_nonneg (freqNormSq m))]
        have hle2 : 2 * Real.pi * Real.sqrt (n : ℝ) * Real.sqrt (freqNormSq m) ≤
            2 * Real.pi * Real.sqrt (n : ℝ) * sobolevWeight 1 m := by
          have hge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          calc 2 * Real.pi * Real.sqrt (n : ℝ) * Real.sqrt (freqNormSq m)
              = Real.sqrt (n : ℝ) * (2 * Real.pi * Real.sqrt (freqNormSq m)) := by ring
            _ ≤ Real.sqrt (n : ℝ) * sobolevWeight 1 m :=
                mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
            _ ≤ (2 * Real.pi) * (Real.sqrt (n : ℝ) * sobolevWeight 1 m) :=
                le_mul_of_one_le_left (by positivity [sobolevWeight_pos 1 m]) hge1
            _ = 2 * Real.pi * Real.sqrt (n : ℝ) * sobolevWeight 1 m := by ring
        have := mul_le_mul_of_nonneg_right hle2 (norm_nonneg x)
        linarith

/-- Smooth periodic Fourier character `e_m(x) = exp(2π i ⟨m, x⟩)`. -/
def torusChar (n : ℕ) (m : Freq n) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (torusCharLin n m x)

@[simp]
theorem torusChar_zero (n : ℕ) (x : Fin n → ℝ) : torusChar n 0 x = 1 := by
  simp [torusChar, torusCharLin_apply]

theorem torusChar_neg (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    torusChar n (-m) x = torusChar n m (-x) := by
  simp [torusChar, map_neg]

theorem torusChar_conj (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    conj (torusChar n m x) = torusChar n (-m) x := by
  rw [torusChar, ← Complex.exp_conj, torusChar]
  congr 1
  simp only [torusCharLin_apply, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Pi.neg_apply, Int.cast_neg]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem torusChar_add (n : ℕ) (m₁ m₂ : Freq n) (x : Fin n → ℝ) :
    torusChar n (m₁ + m₂) x = torusChar n m₁ x * torusChar n m₂ x := by
  rw [torusChar, torusChar, torusChar, ← Complex.exp_add]
  congr 1
  simp only [torusCharLin_apply, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem torusChar_periodic (n : ℕ) (m : Freq n) : IsPeriodicZ (torusChar n m) := by
  intro x k
  rw [torusChar, torusCharLin_add_freq, Complex.exp_add, torusChar]
  have h1 : Complex.exp (((∑ j : Fin n, m j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

theorem norm_torusChar (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    ‖torusChar n m x‖ = 1 := by
  rw [torusChar, Complex.norm_exp]
  have hre : (torusCharLin n m x).re = 0 := by
    simp only [torusCharLin_apply, Complex.re_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [mul_assoc, Complex.mul_re]
  rw [hre, Real.exp_zero]

theorem contDiff_torusChar (n : ℕ) (m : Freq n) : ContDiff ℝ (∞ : ℕ∞ω) (torusChar n m) :=
  Complex.contDiff_exp.comp (torusCharLin n m).contDiff

theorem hasFDerivAt_torusChar (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    HasFDerivAt (torusChar n m) (torusChar n m x • torusCharLin n m) x := by
  have h1 : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (torusCharLin n m x))).restrictScalars ℝ)
      (torusCharLin n m x) :=
    (Complex.hasDerivAt_exp (torusCharLin n m x)).hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp x (torusCharLin n m).hasFDerivAt
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, torusChar]
  ring

theorem fderiv_torusChar (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    fderiv ℝ (torusChar n m) x = torusChar n m x • torusCharLin n m :=
  (hasFDerivAt_torusChar n m x).fderiv

/-- Closed-form iterated Fréchet derivative of `torusChar n m`:
`D^k e_m(x)(v_0, …, v_{k-1}) = e_m(x) * ∏_i L_m(v_i)`. -/
theorem iteratedFDeriv_torusChar_apply (n : ℕ) (m : Freq n) :
    ∀ (k : ℕ) (x : Fin n → ℝ) (v : Fin k → (Fin n → ℝ)),
      iteratedFDeriv ℝ k (torusChar n m) x v =
        torusChar n m x * ∏ i : Fin k, torusCharLin n m (v i)
  | 0, x, _ => by
    simp [iteratedFDeriv_zero_apply]
  | k + 1, x, v => by
    rw [iteratedFDeriv_succ_apply_left]
    have hprev : (fun y => iteratedFDeriv ℝ k (torusChar n m) y (Fin.tail v)) =
        (fun y => torusChar n m y * ∏ i : Fin k, torusCharLin n m (Fin.tail v i)) := by
      ext y; exact iteratedFDeriv_torusChar_apply n m k y (Fin.tail v)
    have hdiff : HasFDerivAt
        (fun y => iteratedFDeriv ℝ k (torusChar n m) y)
        (let M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℂ :=
          ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ |>.compContinuousLinearMap
            (fun _ => torusCharLin n m)
        (torusChar n m x • torusCharLin n m).smulRight M) x := by
      have heq : (fun y => iteratedFDeriv ℝ k (torusChar n m) y) =
          (fun y => torusChar n m y •
            (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ).compContinuousLinearMap
              (fun _ => torusCharLin n m)) := by
        ext y w
        rw [iteratedFDeriv_torusChar_apply n m k y w]
        simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
      rw [heq]
      exact (hasFDerivAt_torusChar n m x).smul_const _
    have happ := congrArg (fun L => L (v 0) (Fin.tail v)) hdiff.fderiv
    rw [happ]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Fin.prod_univ_succ]
    simp only [Fin.tail_def]
    ring

/-- Uniform bound `‖D^k e_m(x)‖ ≤ (2π √n)^k · w_k(m)`. -/
theorem norm_iteratedFDeriv_torusChar_le (n : ℕ) (m : Freq n) (k : ℕ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (torusChar n m) x‖ ≤
      (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * sobolevWeight k m := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (sobolevWeight_pos k m).le) fun v => ?_
  rw [iteratedFDeriv_torusChar_apply, norm_mul, norm_torusChar, one_mul, norm_prod]
  have h1 : ∏ i : Fin k, ‖torusCharLin n m (v i)‖ ≤
      ∏ i : Fin k, (‖torusCharLin n m‖ * ‖v i‖) := by
    gcongr with i _
    exact (torusCharLin n m).le_opNorm (v i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have hpow : ‖torusCharLin n m‖ ^ k ≤
      (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * sobolevWeight k m := by
    calc ‖torusCharLin n m‖ ^ k
        ≤ (2 * Real.pi * Real.sqrt (n : ℝ) * sobolevWeight 1 m) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_torusCharLin_le n m) k
      _ = (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * (sobolevWeight 1 m) ^ k := mul_pow _ _ _
      _ = (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * sobolevWeight k m := by
          congr 1
          rw [sobolevWeight, sobolevWeight, ← Real.rpow_natCast,
            ← Real.rpow_mul (freqBracketSq_pos m).le]
          congr 1; ring
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- Product representation of `torusChar n m`. -/
theorem torusChar_eq_prod (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    torusChar n m x =
      ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (x j : ℂ)) := by
  rw [torusChar, torusCharLin_apply, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring

/-- Orthogonality of `torusChar` on the unit cube `[0, 1]^n`. -/
theorem integral_torusChar (n : ℕ) (m : Freq n) :
    ∫ x in unitCube n, torusChar n m x = if m = 0 then 1 else 0 := by
  simp_rw [torusChar_eq_prod]
  rw [unitCube]
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin n => Set.Ioc (0 : ℝ) 1) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [volume_pi, ← Measure.restrict_pi_pi]
  rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ)
    (f := fun j t => Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)))]
  split_ifs with hm
  · subst hm
    refine Finset.prod_eq_one fun j _ => ?_
    simp [integral_const]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hj
    have hftc : ∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * 1) -
          Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * 0)) /
        (2 * Real.pi * Complex.I * (m j : ℂ)) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (s : ℂ)) /
            (2 * Real.pi * Complex.I * (m j : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ))) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ =>
            2 * Real.pi * Complex.I * (m j : ℂ) * (s : ℂ))
            (2 * Real.pi * Complex.I * (m j : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (2 * Real.pi * Complex.I * (m j : ℂ))
        have hexp : HasDerivAt (fun s : ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (s : ℂ)))
            (Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ)) *
              (2 * Real.pi * Complex.I * (m j : ℂ))) t := hlin.cexp
        have := hexp.div_const (2 * Real.pi * Complex.I * (m j : ℂ))
        convert this using 1
        exact (mul_div_cancel_right₀ _ hc).symm
      have hcont : IntervalIntegrable (fun s : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (s : ℂ))) volume 0 1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
          |>.intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
      simp only [Complex.ofReal_one, Complex.ofReal_zero]; ring
    rw [hftc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * 1) = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (m j)
    rw [h1, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-! ### Sobolev embedding `H^s(𝕋ⁿ) ↪ C^r(𝕋ⁿ)` for `s > r + n / 2` -/

/-- Pointwise evaluation of a Sobolev function `u ∈ H^s(𝕋ⁿ)` (`s > n / 2`) by its
absolutely convergent Fourier series. -/
def sobolevEval (n : ℕ) (s : ℝ) (u : SobolevScalar n s) (x : Fin n → ℝ) : ℝ :=
  ∑' m : Freq n, (u.coeff m * torusChar n m x).re

/-- Complexified Fourier series equals the real-valued `sobolevEval` when `s > n / 2`. -/
theorem sobolevEval_ofReal {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) (u : SobolevScalar n s)
    (x : Fin n → ℝ) :
    (sobolevEval n s u x : ℂ) = ∑' m : Freq n, u.coeff m * torusChar n m x := by
  have hsum : Summable (fun m : Freq n => u.coeff m * torusChar n m x) := by
    refine Summable.of_norm ?_
    refine (summable_norm_coeff hs u).congr fun m => ?_
    rw [norm_mul, norm_torusChar, mul_one]
  have hre : (∑' m : Freq n, u.coeff m * torusChar n m x).re = sobolevEval n s u x := by
    rw [sobolevEval, Complex.re_tsum hsum]
  have hconj : conj (∑' m : Freq n, u.coeff m * torusChar n m x) =
      ∑' m : Freq n, u.coeff m * torusChar n m x := by
    rw [Complex.conj_tsum]
    have h1 := (Equiv.neg (Freq n)).tsum_eq
      (fun m => u.coeff m * torusChar n m x)
    rw [← h1]
    congr 1; ext m
    rw [map_mul, ← u.herm m, torusChar_conj]
    rfl
  have him : (∑' m : Freq n, u.coeff m * torusChar n m x).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp [hre]
  · simp [him]

theorem sobolevEval_periodic (n : ℕ) (s : ℝ) (u : SobolevScalar n s) :
    IsPeriodicZ (sobolevEval n s u) := by
  intro x k
  simp only [sobolevEval, torusChar_periodic n _ x k]

theorem sobolevEval_add {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (u v : SobolevScalar n s) (x : Fin n → ℝ) :
    sobolevEval n s (u + v) x = sobolevEval n s u x + sobolevEval n s v x := by
  have hu : Summable (fun m : Freq n => (u.coeff m * torusChar n m x).re) := by
    refine Summable.of_norm_bounded (summable_norm_coeff hs u) fun m => ?_
    calc |(u.coeff m * torusChar n m x).re|
        ≤ ‖u.coeff m * torusChar n m x‖ := Complex.abs_re_le_norm _
      _ = ‖u.coeff m‖ := by rw [norm_mul, norm_torusChar, mul_one]
  have hv : Summable (fun m : Freq n => (v.coeff m * torusChar n m x).re) := by
    refine Summable.of_norm_bounded (summable_norm_coeff hs v) fun m => ?_
    calc |(v.coeff m * torusChar n m x).re|
        ≤ ‖v.coeff m * torusChar n m x‖ := Complex.abs_re_le_norm _
      _ = ‖v.coeff m‖ := by rw [norm_mul, norm_torusChar, mul_one]
  simp only [sobolevEval, SobolevScalar.add_coeff, add_mul, Complex.add_re]
  exact hu.tsum_add hv

theorem sobolevEval_smul {n : ℕ} {s : ℝ} (r : ℝ) (u : SobolevScalar n s) (x : Fin n → ℝ) :
    sobolevEval n s (r • u) x = r * sobolevEval n s u x := by
  simp only [sobolevEval, SobolevScalar.smul_coeff, mul_assoc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, tsum_mul_left]

theorem sobolevEval_embed {n : ℕ} {s t : ℝ} (hst : s ≤ t) (u : SobolevScalar n t)
    (x : Fin n → ℝ) :
    sobolevEval n s (sobolevEmbed hst u) x = sobolevEval n t u x := by
  simp only [sobolevEval, sobolevEmbed_coeff]

/-- Complex Sobolev evaluation is `C^r` for `s > r + n / 2` with explicit `C^r` norm bound. -/
theorem contDiff_and_bound_sobolevEvalC {n : ℕ} {s : ℝ} {r : ℕ}
    (hs : (r : ℝ) + (n : ℝ) / 2 < s) (u : SobolevScalar n s) :
    ContDiff ℝ r (fun x => ∑' m : Freq n, u.coeff m * torusChar n m x) ∧
    ∀ k : ℕ, k ≤ r → ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ k (fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x‖ ≤
        (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
          Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-(s - (k : ℝ)))) * ‖u‖ := by
  let f : Freq n → (Fin n → ℝ) → ℂ := fun m x => u.coeff m * torusChar n m x
  let bound : ℕ → Freq n → ℝ := fun k m =>
    (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * (sobolevWeight k m * ‖u.coeff m‖)
  have hsmooth : ∀ m, ContDiff ℝ r (f m) := fun m =>
    contDiff_const.mul ((contDiff_torusChar n m).of_le (by simp))
  have hbound : ∀ k : ℕ, k ≤ r → ∀ m x, ‖iteratedFDeriv ℝ k (f m) x‖ ≤ bound k m := by
    intro k _ m x
    have hsm : iteratedFDeriv ℝ k (f m) x = u.coeff m • iteratedFDeriv ℝ k (torusChar n m) x :=
      iteratedFDeriv_const_smul_apply (f := torusChar n m) (a := u.coeff m)
        ((contDiff_torusChar n m).contDiffAt.of_le (by simp))
    rw [hsm, norm_smul]
    calc ‖u.coeff m‖ * ‖iteratedFDeriv ℝ k (torusChar n m) x‖
        ≤ ‖u.coeff m‖ * ((2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * sobolevWeight k m) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_torusChar_le n m k x) (norm_nonneg _)
      _ = bound k m := by dsimp only [bound]; ring
  have hsumm : ∀ k : ℕ, k ≤ r → Summable (bound k) := fun k hk =>
    (summable_weight_mul_coeff (r := (k : ℝ)) (by
      have : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk
      linarith) u).mul_left _
  have hcd : ContDiff ℝ r (fun x => ∑' m, f m x) :=
    contDiff_tsum hsmooth (fun k hk => hsumm k (Nat.cast_le.mp hk))
      (fun k m x hk => hbound k (Nat.cast_le.mp hk) m x)
  refine ⟨hcd, fun k hk x => ?_⟩
  have hterm := iteratedFDeriv_tsum_apply (N := (r : ℕ∞)) hsmooth
    (fun j hj => hsumm j (Nat.cast_le.mp hj))
    (fun j m y hj => hbound j (Nat.cast_le.mp hj) m y) (Nat.cast_le.mpr hk) x
  rw [hterm]
  have hns : Summable (fun m => ‖iteratedFDeriv ℝ k (f m) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hbound k hk m x) (hsumm k hk)
  calc ‖∑' m, iteratedFDeriv ℝ k (f m) x‖
      ≤ ∑' m, ‖iteratedFDeriv ℝ k (f m) x‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' m, bound k m := Summable.tsum_le_tsum (fun m => hbound k hk m x) hns (hsumm k hk)
    _ = (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
          ∑' m, sobolevWeight k m * ‖u.coeff m‖ := by
        simp only [bound]; rw [tsum_mul_left]
    _ ≤ (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
          (Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-(s - (k : ℝ)))) * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (tsum_weight_mul_coeff_le (r := (k : ℝ)) (by
            have : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk
            linarith) u) (by positivity)
    _ = _ := by ring

/-- **Sobolev embedding `H^s(𝕋ⁿ) ↪ C^r(𝕋ⁿ)`**: `sobolevEval n s u` is `C^r` with uniform `C^r`
norm bound controlled by `‖u‖_{H^s}` for all `s > r + n / 2`. -/
theorem sobolevEval_contDiff_and_bound {n : ℕ} {s : ℝ} {r : ℕ}
    (hs : (r : ℝ) + (n : ℝ) / 2 < s) (u : SobolevScalar n s) :
    ContDiff ℝ r (sobolevEval n s u) ∧
    ∀ k : ℕ, k ≤ r → ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ k (sobolevEval n s u) x‖ ≤
        (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
          Real.sqrt (∑' m : Freq n, (freqBracketSq m) ^ (-(s - (k : ℝ)))) * ‖u‖ := by
  have hs0 : (n : ℝ) / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hC := contDiff_and_bound_sobolevEvalC hs u
  have heq : sobolevEval n s u =
      fun x => Complex.reCLM (∑' m : Freq n, u.coeff m * torusChar n m x) := by
    ext x
    have h := congrArg Complex.re (sobolevEval_ofReal hs0 u x)
    simpa [Complex.reCLM_apply] using h
  rw [heq]
  refine ⟨Complex.reCLM.contDiff.comp hC.1, fun k hk x => ?_⟩
  have hcomp := Complex.reCLM.iteratedFDeriv_comp_left (hC.1.contDiffAt (x := x))
    (by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k
    (⇑Complex.reCLM ∘ fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x‖ ≤ _
  rw [hcomp]
  calc ‖Complex.reCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x)‖
      ≤ ‖Complex.reCLM‖ *
          ‖iteratedFDeriv ℝ k (fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
        simpa [one_mul, Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z
    _ = ‖iteratedFDeriv ℝ k (fun y => ∑' m : Freq n, u.coeff m * torusChar n m y) x‖ := one_mul _
    _ ≤ _ := hC.2 k hk x

/-- **Fourier coefficient recovery** for `sobolevEval` (`s > n / 2`). -/
theorem sobolevEval_fourier_coeff {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (u : SobolevScalar n s) (k : Freq n) :
    ∫ x in unitCube n, (sobolevEval n s u x : ℂ) * torusChar n (-k) x = u.coeff k := by
  have hrew : (fun x => (sobolevEval n s u x : ℂ) * torusChar n (-k) x) =
      (fun x => ∑' m : Freq n, u.coeff m * torusChar n (m + -k) x) := by
    ext x
    rw [sobolevEval_ofReal hs u x, ← tsum_mul_right]
    congr 1; ext m
    rw [mul_assoc, torusChar_add]
  rw [hrew]
  have hvol : volume (unitCube n) = 1 := by
    rw [unitCube, Real.volume_pi_Ioc]; simp
  have hint_m : ∀ m : Freq n,
      IntegrableOn (fun x => u.coeff m * torusChar n (m + -k) x) (unitCube n) volume := fun m =>
    (continuous_const.mul (contDiff_torusChar n _).continuous).continuousOn
      |>.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      |>.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
  have hsum_enorm : (∑' m : Freq n, ∫⁻ x in unitCube n, ‖u.coeff m * torusChar n (m + -k) x‖ₑ) =
      ENNReal.ofReal (∑' m : Freq n, ‖u.coeff m‖) := by
    have hterm : ∀ m, ∫⁻ x in unitCube n, ‖u.coeff m * torusChar n (m + -k) x‖ₑ =
        ENNReal.ofReal ‖u.coeff m‖ := fun m => by
      have hn : ∀ x, ‖u.coeff m * torusChar n (m + -k) x‖ₑ = ENNReal.ofReal ‖u.coeff m‖ :=
        fun x => by
          rw [← ofReal_norm, norm_mul, norm_torusChar, mul_one]
      simp_rw [hn, setLIntegral_const, hvol, mul_one]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _)
      (summable_norm_coeff hs u)).symm
  have hswap := MeasureTheory.integral_tsum (fun m => (hint_m m).aestronglyMeasurable)
    (by rw [hsum_enorm]; exact ENNReal.ofReal_ne_top)
  rw [hswap]
  have heval : ∀ m : Freq n,
      ∫ x in unitCube n, u.coeff m * torusChar n (m + -k) x =
        if m = k then u.coeff k else 0 := fun m => by
    rw [integral_const_mul, integral_torusChar]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : m + -k ≠ 0 := by
        intro h; exact hmk (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h))
      simp [hmk, hne]
  simp_rw [heval]
  simp

/-- Injectivity of Sobolev evaluation `H^s(𝕋ⁿ) → C(𝕋ⁿ)` for `s > n / 2`. -/
theorem sobolevEval_injective {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    Function.Injective (sobolevEval n s) := by
  intro u v huv
  ext k
  rw [← sobolevEval_fourier_coeff hs u k, ← sobolevEval_fourier_coeff hs v k, huv]

/-- `partialDeriv` intertwines with classical `fderiv` under `sobolevEval` for `s > 1 + n / 2`. -/
theorem sobolevEval_partialDeriv {n : ℕ} {s : ℝ} (hs : 1 + (n : ℝ) / 2 < s)
    (j : Fin n) (u : SobolevScalar n s) (x : Fin n → ℝ) :
    fderiv ℝ (sobolevEval n s u) x (Pi.single j 1) =
      sobolevEval n (s - 1) (partialDeriv n j (s - 1) s (by linarith) u) x := by
  have hs0 : (n : ℝ) / 2 < s := by linarith
  have hs1 : (n : ℝ) / 2 < s - 1 := by linarith
  let f : Freq n → (Fin n → ℝ) → ℂ := fun m y => u.coeff m * torusChar n m y
  have hsmooth : ∀ m, ContDiff ℝ (1 : ℕ) (f m) := fun m =>
    contDiff_const.mul ((contDiff_torusChar n m).of_le (by simp))
  have hbound : ∀ k : ℕ, k ≤ 1 → ∀ m y,
      ‖iteratedFDeriv ℝ k (f m) y‖ ≤
        (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * (sobolevWeight k m * ‖u.coeff m‖) := by
    intro k _ m y
    have hsm : iteratedFDeriv ℝ k (f m) y = u.coeff m • iteratedFDeriv ℝ k (torusChar n m) y :=
      iteratedFDeriv_const_smul_apply (f := torusChar n m) (a := u.coeff m)
        ((contDiff_torusChar n m).contDiffAt.of_le (by simp))
    rw [hsm, norm_smul]
    calc ‖u.coeff m‖ * ‖iteratedFDeriv ℝ k (torusChar n m) y‖
        ≤ ‖u.coeff m‖ * ((2 * Real.pi * Real.sqrt (n : ℝ)) ^ k * sobolevWeight k m) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_torusChar_le n m k y) (norm_nonneg _)
      _ = _ := by ring
  have hsumm : ∀ k : ℕ, k ≤ 1 →
      Summable (fun m => (2 * Real.pi * Real.sqrt (n : ℝ)) ^ k *
        (sobolevWeight k m * ‖u.coeff m‖)) := fun k hk =>
    (summable_weight_mul_coeff (r := (k : ℝ)) (by
      have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      linarith) u).mul_left _
  have hterm := iteratedFDeriv_tsum_apply (N := ((1 : ℕ) : ℕ∞)) hsmooth
    (fun k hk => hsumm k (Nat.cast_le.mp hk))
    (fun k m y hk => hbound k (Nat.cast_le.mp hk) m y) (k := 1) le_rfl x
  have hC := (contDiff_and_bound_sobolevEvalC (r := 1) (by simpa using hs) u).1
  have heq : sobolevEval n s u = fun y => Complex.reCLM (∑' m, f m y) := by
    ext y; simpa [f, Complex.reCLM_apply] using congrArg Complex.re (sobolevEval_ofReal hs0 u y)
  rw [heq]
  have hfderiv_re : fderiv ℝ (fun y => Complex.reCLM (∑' m, f m y)) x =
      Complex.reCLM.comp (fderiv ℝ (fun y => ∑' m, f m y) x) :=
    (Complex.reCLM.hasFDerivAt.comp x (hC.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hfderiv_re, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hfd_eval : fderiv ℝ (fun y => ∑' m, f m y) x (Pi.single j 1) =
      ∑' m, fderiv ℝ (f m) x (Pi.single j 1) := by
    have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Fin n → ℝ) ℂ =>
      M (fun _ => Pi.single j 1)) hterm
    have hsum_m : Summable (fun m => iteratedFDeriv ℝ 1 (f m) x) :=
      Summable.of_norm_bounded (hsumm 1 le_rfl) fun m => hbound 1 le_rfl m x
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Fin n → ℝ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Fin n → ℝ) ℂ (fun _ => Pi.single j 1)
    have h2 : (∑' m, iteratedFDeriv ℝ 1 (f m) x) (fun _ => Pi.single j 1) =
        ∑' m, (iteratedFDeriv ℝ 1 (f m) x) (fun _ => Pi.single j 1) :=
      (ev.hasSum hsum_m.hasSum).tsum_eq.symm
    rw [h2] at h1
    simpa only [iteratedFDeriv_one_apply] using h1
  rw [hfd_eval]
  have hterm_eq : ∀ m, fderiv ℝ (f m) x (Pi.single j 1) =
      (partialDeriv n j (s - 1) s (by linarith) u).coeff m * torusChar n m x := by
    intro m
    have hd : fderiv ℝ (f m) x = u.coeff m • fderiv ℝ (torusChar n m) x := by
      have h := ((hasFDerivAt_torusChar n m x).const_mul (u.coeff m)).fderiv
      rw [fderiv_torusChar]
      simpa only [f, smul_assoc] using h
    rw [hd, fderiv_torusChar, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, torusCharLin_apply, partialDeriv_coeff]
    have hsum : ∑ i : Fin n, ((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I *
        ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ) =
        ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]; ring
  simp_rw [hterm_eq]
  rw [← sobolevEval_ofReal hs1 _ x, Complex.ofReal_re]

/-! ### Intersection of all Sobolev spaces equals `SmoothPeriodic n` -/

/-- The projective limit `⋂_{s ∈ ℝ} H^s(𝕋ⁿ)`. -/
@[ext]
structure AllSobolev (n : ℕ) where
  /-- Component in `H^s(𝕋ⁿ)` for every `s : ℝ`. -/
  atLevel : ∀ s : ℝ, SobolevScalar n s
  /-- Compatibility under the canonical inclusions `H^t ↪ H^s`. -/
  compat : ∀ {s t : ℝ} (hst : s ≤ t), sobolevEmbed hst (atLevel t) = atLevel s

namespace AllSobolev

instance (n : ℕ) : Zero (AllSobolev n) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩
instance (n : ℕ) : Add (AllSobolev n) := ⟨fun u v => ⟨fun s => u.atLevel s + v.atLevel s,
  fun h => by rw [map_add, u.compat h, v.compat h]⟩⟩
instance (n : ℕ) : Neg (AllSobolev n) := ⟨fun u => ⟨fun s => -u.atLevel s,
  fun h => by rw [map_neg, u.compat h]⟩⟩
instance (n : ℕ) : Sub (AllSobolev n) := ⟨fun u v => ⟨fun s => u.atLevel s - v.atLevel s,
  fun h => by rw [map_sub, u.compat h, v.compat h]⟩⟩
instance (n : ℕ) : SMul ℝ (AllSobolev n) := ⟨fun r u => ⟨fun s => r • u.atLevel s,
  fun h => by rw [map_smul, u.compat h]⟩⟩

instance (n : ℕ) : AddCommGroup (AllSobolev n) where
  add_assoc _ _ _ := by ext s m; exact add_assoc _ _ _
  zero_add _ := by ext s m; exact zero_add _
  add_zero _ := by ext s m; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext s m; exact neg_add_cancel _
  add_comm _ _ := by ext s m; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext s m; exact sub_eq_add_neg _ _

instance (n : ℕ) : Module ℝ (AllSobolev n) where
  one_smul u := by ext s m; exact one_smul ℝ ((u.atLevel s).coeff m)
  mul_smul r s u := by ext t m; exact mul_smul r s ((u.atLevel t).coeff m)
  smul_zero r := by ext s m; exact smul_zero r
  smul_add r u v := by ext s m; exact smul_add r ((u.atLevel s).coeff m) ((v.atLevel s).coeff m)
  add_smul r s u := by ext t m; exact add_smul r s ((u.atLevel t).coeff m)
  zero_smul u := by ext s m; exact zero_smul ℝ ((u.atLevel s).coeff m)

end AllSobolev

/-- Periodic Fourier coefficient of a function on `ℝⁿ`. -/
def periodicFourierCoeff (n : ℕ) (f : (Fin n → ℝ) → ℝ) (m : Freq n) : ℂ :=
  ∫ x in unitCube n, (f x : ℂ) * torusChar n (-m) x

theorem periodicFourierCoeff_herm (n : ℕ) (f : (Fin n → ℝ) → ℝ) (m : Freq n) :
    periodicFourierCoeff n f (-m) = conj (periodicFourierCoeff n f m) := by
  rw [periodicFourierCoeff, periodicFourierCoeff, neg_neg, ← integral_conj]
  congr 1; ext x
  rw [map_mul, Complex.conj_ofReal, torusChar_conj, neg_neg]

/-- One-dimensional integration by parts for periodic `C^1` functions on `[0, 1]`. -/
theorem interval_ibp_periodic_char (g : ℝ → ℝ) (hg : ContDiff ℝ (1 : ℕ) g)
    (hper : g 1 = g 0) (k : ℤ) :
    ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I *
      (∫ t in (0 : ℝ)..1, (g t : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) =
    ∫ t in (0 : ℝ)..1, ((deriv g t : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
  let c : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
  let e : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ))
  have he_deriv : ∀ t, HasDerivAt e (c * e t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa [e, mul_comm] using hlin.cexp
  have hg_deriv : ∀ t, HasDerivAt (fun s => (g s : ℂ)) ((deriv g t : ℝ) : ℂ) t := fun t =>
    (hg.differentiable (by simp) t).hasDerivAt.ofReal_comp
  have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (g s : ℂ) * e s)
        (((deriv g t : ℝ) : ℂ) * e t + (g t : ℂ) * (c * e t)) t := fun t _ =>
    (hg_deriv t).mul (he_deriv t)
  have hcont1 : Continuous (fun t => ((deriv g t : ℝ) : ℂ) * e t) :=
    (Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont2 : Continuous (fun t => (g t : ℂ) * (c * e t)) :=
    (Complex.continuous_ofReal.comp hg.continuous).mul
      (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    ((hcont1.add hcont2).intervalIntegrable 0 1)
  have he1 : e 1 = 1 := by
    simp only [e, c, Complex.ofReal_one, mul_one]
    have h := Complex.exp_int_mul_two_pi_mul_I (-k)
    convert h using 2; push_cast; ring
  have he0 : e 0 = 1 := by simp [e]
  rw [hper, he1, he0, sub_self] at hftc
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
    (hcont2.intervalIntegrable 0 1)] at hftc
  have hfac : ∫ t in (0 : ℝ)..1, (g t : ℂ) * (c * e t) =
      c * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hfac] at hftc
  have hc_neg : -c = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [c]; push_cast; ring
  have hrew : ∀ t : ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = e t := fun t => by
    simp only [e, c, neg_mul]
  simp_rw [hrew]
  calc ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t
      = -(c * ∫ t in (0 : ℝ)..1, (g t : ℂ) * e t) := by rw [← hc_neg]; ring
    _ = ∫ t in (0 : ℝ)..1, ((deriv g t : ℝ) : ℂ) * e t :=
        (eq_neg_of_add_eq_zero_left hftc).symm

/-- Integration by parts on `𝕋ⁿ`: `2π i m_j · c_m(f) = c_m(∂_j f)`. -/
theorem periodicFourierCoeff_partialDeriv (n : ℕ) (j : Fin n) (f : SmoothPeriodic n) (m : Freq n) :
    ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * periodicFourierCoeff n f m =
      periodicFourierCoeff n (SmoothPeriodic.partialDeriv n j f) m := by
  cases n with
  | zero => exact j.elim0
  | succ k =>
    have hins_cont : Continuous (fun p : ℝ × (Fin k → ℝ) =>
        j.insertNth (α := fun _ => ℝ) p.1 p.2) := by
      refine continuous_pi fun i => ?_
      by_cases hi : i = j
      · subst i; simp_rw [Fin.insertNth_apply_same]; exact continuous_fst
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        simp_rw [Fin.insertNth_apply_succAbove]
        exact (continuous_apply r).comp continuous_snd
    have hfub : ∀ (g : SmoothPeriodic (k + 1)),
        periodicFourierCoeff (k + 1) g m =
          ∫ y in Set.pi Set.univ (fun _ : Fin k => Set.Ioc (0 : ℝ) 1),
            ∫ t in (0 : ℝ)..1,
              (g (j.insertNth (α := fun _ => ℝ) t y) : ℂ) *
                torusChar (k + 1) (-m) (j.insertNth (α := fun _ => ℝ) t y) := by
      intro g
      rw [periodicFourierCoeff]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm
      have he_eq : ∀ p : ℝ × (Fin k → ℝ), e p = j.insertNth (α := fun _ => ℝ) p.1 p.2 :=
        fun _ => rfl
      have hmp : MeasurePreserving e
          ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
          (volume : Measure (Fin (k + 1) → ℝ)) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm
      have hpre : e ⁻¹' unitCube (k + 1) =
          Set.Ioc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Ioc (0 : ℝ) 1) := by
        ext ⟨t, y⟩
        simp only [Set.mem_preimage, unitCube, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_prod, he_eq]
        refine ⟨fun h => ⟨by simpa using h j, fun r => by simpa using h (j.succAbove r)⟩, ?_⟩
        rintro ⟨ht, hy⟩ i
        by_cases hi : i = j
        · subst hi; simpa [Fin.insertNth_apply_same] using ht
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simpa [Fin.insertNth_apply_succAbove] using hy r
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
      have hint : Integrable
          (fun p : ℝ × (Fin k → ℝ) => (g (e p) : ℂ) * torusChar (k + 1) (-m) (e p))
          (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
            ((volume : Measure (Fin k → ℝ)).restrict
              (Set.pi Set.univ fun _ : Fin k => Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        have hcont : Continuous (fun p : ℝ × (Fin k → ℝ) =>
            (g (j.insertNth (α := fun _ => ℝ) p.1 p.2) : ℂ) *
              torusChar (k + 1) (-m) (j.insertNth (α := fun _ => ℝ) p.1 p.2)) :=
          (Complex.continuous_ofReal.comp (g.continuous.comp hins_cont)).mul
            ((contDiff_torusChar (k + 1) (-m)).continuous.comp hins_cont)
        exact hcont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
          |>.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
            (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self))
      rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
      refine setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun y _ => ?_
      rw [intervalIntegral.integral_of_le zero_le_one]; rfl
    rw [hfub f, hfub (SmoothPeriodic.partialDeriv (k + 1) j f), ← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun y _ => ?_
    let g1 : ℝ → ℝ := fun t => f (j.insertNth (α := fun _ => ℝ) t y)
    have hsplit : ∀ t : ℝ, torusChar (k + 1) (-m) (j.insertNth (α := fun _ => ℝ) t y) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m j : ℂ) * (t : ℂ))) *
        ∏ r : Fin k,
          Complex.exp (-(2 * Real.pi * Complex.I * (m (j.succAbove r) : ℂ) * (y r : ℂ))) := by
      intro t
      rw [torusChar_eq_prod, Fin.prod_univ_succAbove _ j]
      congr 1
      · simp [Fin.insertNth_apply_same]
      · refine Finset.prod_congr rfl fun r _ => ?_
        simp [Fin.insertNth_apply_succAbove]
    have hg1_cd : ContDiff ℝ (1 : ℕ) g1 := by
      have hins : ContDiff ℝ (1 : ℕ) (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
        refine contDiff_pi.mpr fun i => ?_
        by_cases hi : i = j
        · subst i; simp_rw [Fin.insertNth_apply_same]; exact contDiff_id
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simp_rw [Fin.insertNth_apply_succAbove]; exact contDiff_const
      exact (f.smooth.of_le (by simp)).comp hins
    have hg1_per : g1 1 = g1 0 := by
      dsimp only [g1]
      have hvec : j.insertNth (α := fun _ => ℝ) (1 : ℝ) y =
          j.insertNth (α := fun _ => ℝ) (0 : ℝ) y +
            fun i => ((Pi.single j (1 : ℤ) : Freq (k + 1)) i : ℝ) := by
        ext i
        by_cases hi : i = j
        · subst i; simp [Fin.insertNth_apply_same]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      rw [hvec, f.periodic]
    have hg1_deriv : ∀ t : ℝ,
        deriv g1 t =
          SmoothPeriodic.partialDeriv (k + 1) j f (j.insertNth (α := fun _ => ℝ) t y) := by
      intro t
      let L : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single j (1 : ℝ))
      have hins_fd : HasFDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y) L t := by
        have h : HasFDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y)
            (ContinuousLinearMap.pi fun i => if i = j then (1 : ℝ →L[ℝ] ℝ) else 0) t :=
          hasFDerivAt_pi.mpr fun i => by
            by_cases hi : i = j
            · subst i
              rw [ite_eq_left rfl]
              have h0 : HasFDerivAt (fun s : ℝ => s) (1 : ℝ →L[ℝ] ℝ) t := hasFDerivAt_id t
              simp_rw [Fin.insertNth_apply_same]; exact h0
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              rw [ite_eq_right (Fin.succAbove_ne j r)]
              have hr : HasFDerivAt (fun _ : ℝ => y r) (0 : ℝ →L[ℝ] ℝ) t :=
                hasFDerivAt_const (y r) t
              simp_rw [Fin.insertNth_apply_succAbove]; exact hr
        refine h.congr_fderiv ?_
        ext s
        by_cases hs : s = j <;> simp [hs, L, ContinuousLinearMap.smulRight_apply]
      have hins_deriv : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s y)
          (Pi.single j (1 : ℝ)) t := by
        simpa [L, ContinuousLinearMap.smulRight_apply] using hins_fd.hasDerivAt
      exact ((f.smooth.differentiable (by simp)
        (j.insertNth (α := fun _ => ℝ) t y)).hasFDerivAt.comp_hasDerivAt t hins_deriv).deriv
    set C0 : ℂ := ∏ r : Fin k,
      Complex.exp (-(2 * Real.pi * Complex.I * (m (j.succAbove r) : ℂ) * (y r : ℂ)))
    simp_rw [hsplit, ← mul_assoc]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← mul_assoc]
    congr 1
    simpa only [g1, hg1_deriv] using interval_ibp_periodic_char g1 hg1_cd hg1_per (m j)

/-- Iterated integration by parts on `𝕋ⁿ`: `(2π i m_j)^p · c_m(f) = c_m(∂_j^p f)`. -/
theorem periodicFourierCoeff_iterPartialDeriv (n : ℕ) (j : Fin n) (f : SmoothPeriodic n)
    (m : Freq n) :
    ∀ p : ℕ,
      (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) ^ p * periodicFourierCoeff n f m =
        periodicFourierCoeff n (SmoothPeriodic.iterPartialDeriv n j p f) m
  | 0 => by simp [SmoothPeriodic.iterPartialDeriv]
  | p + 1 => by
    rw [SmoothPeriodic.iterPartialDeriv, ← periodicFourierCoeff_partialDeriv, pow_succ', mul_assoc,
      periodicFourierCoeff_iterPartialDeriv n j f m p]

/-- Every `f : SmoothPeriodic n` has rapidly decaying Fourier coefficients, giving an element
of `SobolevScalar n s` for every `s : ℝ`. -/
def smoothToSobolev (n : ℕ) (s : ℝ) (f : SmoothPeriodic n) : SobolevScalar n s where
  coeff := periodicFourierCoeff n f
  herm := periodicFourierCoeff_herm n f
  memℓp := by
    let p : ℕ := max 0 (Nat.ceil (max s 0 + (n : ℝ) / 2 + 1))
    have hp_ge : s + (n : ℝ) / 2 + 1 ≤ (p : ℝ) := by
      have h1 : max s 0 + (n : ℝ) / 2 + 1 ≤ (Nat.ceil (max s 0 + (n : ℝ) / 2 + 1) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (max s 0 + (n : ℝ) / 2 + 1) ≤ p := le_max_right _ _
      have h3 : (Nat.ceil (max s 0 + (n : ℝ) / 2 + 1) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
      linarith [le_max_left s 0]
    have hbd_f := f.exists_bound
    have hbd_d : ∀ j : Fin n, ∃ Mj : ℝ, 0 ≤ Mj ∧
        ∀ x, |SmoothPeriodic.iterPartialDeriv n j p f x| ≤ Mj := fun j =>
      (SmoothPeriodic.iterPartialDeriv n j p f).exists_bound
    choose Mf hMf_nn hMf using hbd_f; choose Md hMd_nn hMd using hbd_d
    let C : ℝ := Mf + ∑ j : Fin n, Md j
    have hC_nn : 0 ≤ C := add_nonneg hMf_nn (Finset.sum_nonneg fun j _ => hMd_nn j)
    have hcoeff_bd : ∀ g : SmoothPeriodic n, ∀ M : ℝ, 0 ≤ M → (∀ x, |g x| ≤ M) →
        ∀ m : Freq n, ‖periodicFourierCoeff n g m‖ ≤ M := fun g M _ hgb m => by
      rw [periodicFourierCoeff]
      have hvol : volume (unitCube n) = 1 := by rw [unitCube, Real.volume_pi_Ioc]; simp
      calc ‖∫ x in unitCube n, (g x : ℂ) * torusChar n (-m) x‖
          ≤ M * (volume (unitCube n)).toReal :=
            norm_setIntegral_le_of_norm_le_const (by rw [hvol]; simp) fun x _ => by
              rw [norm_mul, norm_torusChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact hgb x
        _ = M := by rw [hvol]; simp
    have hdec : ∀ m : Freq n, (sobolevWeight p m) ^ 2 * ‖periodicFourierCoeff n f m‖ ^ 2 ≤
          ((n + 1 : ℝ) ^ p * C) ^ 2 := fun m => by
      have hsum_le : (freqBracketSq m) ^ p ≤
          (n + 1 : ℝ) ^ p * (1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p)) := by
        have h1 : freqBracketSq m = 1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ 2 := by
          rw [freqBracketSq, freqNormSq, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_pow, sq_abs]; ring
        rw [h1]
        let val : Option (Fin n) → ℝ := fun o =>
          match o with | none => 1 | some j => (2 * Real.pi * |(m j : ℝ)|) ^ 2
        obtain ⟨o0, _, ho0⟩ := Finset.exists_max_image (Finset.univ : Finset (Option (Fin n)))
          val Finset.univ_nonempty
        have hle1 : 1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ 2 ≤ (n + 1 : ℝ) * val o0 := by
          rw [show (1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ 2) =
            ∑ o : Option (Fin n), val o from (Fintype.sum_option val).symm]
          calc ∑ o : Option (Fin n), val o ≤ ∑ _o : Option (Fin n), val o0 :=
                Finset.sum_le_sum fun o _ => ho0 o (Finset.mem_univ o)
            _ = (n + 1 : ℝ) * val o0 := by
                simp [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        have hle2 : (val o0) ^ p ≤ 1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p) := by
          cases o0 with
          | none =>
            simp only [val, one_pow]
            have hnn : 0 ≤ ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
          | some j =>
            rw [show (val (some j)) ^ p = (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p) from by
              dsimp only [val]; rw [← pow_mul]]
            linarith [Finset.single_le_sum (f := fun i => (2 * Real.pi * |(m i : ℝ)|) ^ (2 * p))
              (fun _ _ => by positivity) (Finset.mem_univ j)]
        calc (1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ 2) ^ p
            ≤ ((n + 1 : ℝ) * val o0) ^ p := pow_le_pow_left₀ (by positivity) hle1 p
          _ = (n + 1 : ℝ) ^ p * (val o0) ^ p := mul_pow _ _ _
          _ ≤ (n + 1 : ℝ) ^ p * (1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p)) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
      have hterm_bd : (1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p)) *
          ‖periodicFourierCoeff n f m‖ ^ 2 ≤ C ^ 2 := by
        rw [add_mul, one_mul, Finset.sum_mul]
        have h0 : ‖periodicFourierCoeff n f m‖ ≤ Mf := hcoeff_bd f Mf hMf_nn hMf m
        have hj : ∀ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p) *
            ‖periodicFourierCoeff n f m‖ ^ 2 ≤ (Md j) ^ 2 := fun j => by
          have hibp := congrArg norm (periodicFourierCoeff_iterPartialDeriv n j f m p)
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hibp
          have hle := hcoeff_bd (SmoothPeriodic.iterPartialDeriv n j p f)
            (Md j) (hMd_nn j) (hMd j) m
          have hsq : ((2 * Real.pi * |(m j : ℝ)|) ^ p *
              ‖periodicFourierCoeff n f m‖) ^ 2 ≤ (Md j) ^ 2 := by
            rw [hibp]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          simpa only [mul_pow, ← pow_mul, mul_comm 2 p] using hsq
        have hsum_sq : Mf ^ 2 + ∑ j : Fin n, (Md j) ^ 2 ≤ C ^ 2 := by
          dsimp only [C]
          have hnn : 0 ≤ ∑ j : Fin n, Md j := Finset.sum_nonneg fun j _ => hMd_nn j
          have hsq_sum : ∑ j : Fin n, (Md j) ^ 2 ≤ (∑ j : Fin n, Md j) ^ 2 := by
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hMd_nn j
          nlinarith
        have h0sq : ‖periodicFourierCoeff n f m‖ ^ 2 ≤ Mf ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h0 2
        linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j]
      have hw_sq : (sobolevWeight p m) ^ 2 = (freqBracketSq m) ^ p := by
        rw [sobolevWeight_sq, Real.rpow_natCast]
      rw [hw_sq]
      calc (freqBracketSq m) ^ p * ‖periodicFourierCoeff n f m‖ ^ 2
          ≤ (n + 1 : ℝ) ^ p * ((1 + ∑ j : Fin n, (2 * Real.pi * |(m j : ℝ)|) ^ (2 * p)) *
              ‖periodicFourierCoeff n f m‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg ‖periodicFourierCoeff n f m‖)
            linarith
        _ ≤ (n + 1 : ℝ) ^ p * C ^ 2 := mul_le_mul_of_nonneg_left hterm_bd (by positivity)
        _ ≤ ((n + 1 : ℝ) ^ p * C) ^ 2 := by
            rw [mul_pow]
            have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ p := one_le_pow₀ (by linarith)
            calc (n + 1 : ℝ) ^ p * C ^ 2
                = 1 * ((n + 1 : ℝ) ^ p * C ^ 2) := (one_mul _).symm
              _ ≤ (n + 1 : ℝ) ^ p * ((n + 1 : ℝ) ^ p * C ^ 2) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = ((n + 1 : ℝ) ^ p) ^ 2 * C ^ 2 := by ring
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, mul_pow]
    have hdom := (summable_freqBracketSq_rpow (n := n) (α := (p : ℝ) - s) (by linarith)).mul_left
      (((n + 1 : ℝ) ^ p * C) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom
    have hsplit : (sobolevWeight s m) ^ 2 =
        (freqBracketSq m) ^ (-((p : ℝ) - s)) * (sobolevWeight p m) ^ 2 := by
      rw [sobolevWeight_sq, sobolevWeight_sq, ← Real.rpow_add (freqBracketSq_pos m)]
      congr 1; ring
    rw [Real.norm_of_nonneg (sobolevWeight_pos s m).le, hsplit, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left (hdec m)
      (Real.rpow_nonneg (freqBracketSq_pos m).le (-((p : ℝ) - s)))
    linarith

@[simp]
theorem smoothToSobolev_coeff (n : ℕ) (s : ℝ) (f : SmoothPeriodic n) (m : Freq n) :
    (smoothToSobolev n s f).coeff m = periodicFourierCoeff n f m := rfl

/-- Quotient projection `ℝⁿ → 𝕋ⁿ = UnitAddTorus (Fin n)`. -/
def torusProj (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

theorem torusProj_surjective (n : ℕ) : Function.Surjective (torusProj n) := fun t =>
  ⟨fun i => (t i).out, by ext i; simp [torusProj, Quotient.out_eq]⟩

theorem torusProj_continuous (n : ℕ) : Continuous (torusProj n) :=
  continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)

theorem torusProj_isOpenMap (n : ℕ) : IsOpenMap (torusProj n) :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem torusProj_eq_iff {n : ℕ} (x y : Fin n → ℝ) :
    torusProj n x = torusProj n y ↔ ∃ k : Freq n, y = x + fun i => (k i : ℝ) := by
  constructor
  · intro hy
    have hmem : ∀ i : Fin n, ∃ k : ℤ, y i - x i = (k : ℝ) := fun i => by
      have hi : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hy i
      have hsub := QuotientAddGroup.eq_iff_sub_mem.mp hi.symm
      rw [AddSubgroup.mem_zmultiples_iff] at hsub
      rcases hsub with ⟨k, hk⟩
      exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
    choose k hk using hmem
    exact ⟨k, funext fun i => by simp only [Pi.add_apply]; linarith [hk i]⟩
  · rintro ⟨k, rfl⟩
    ext i
    simp only [torusProj, Pi.add_apply]
    rw [QuotientAddGroup.eq_iff_sub_mem]
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k i, ?_⟩
    simp [zsmul_eq_mul]

/-- Descent of a continuous `ℤⁿ`-periodic function to `C(UnitAddTorus (Fin n), α)`. -/
def periodicToTorusCMap {n : ℕ} {α : Type*} [TopologicalSpace α]
    (f : (Fin n → ℝ) → α) (hf : Continuous f) (hper : IsPeriodicZ f) :
    C(UnitAddTorus (Fin n), α) where
  toFun t := f (Classical.choose (torusProj_surjective n t))
  continuous_toFun := by
    have hquot : Topology.IsQuotientMap (torusProj n) :=
      (torusProj_isOpenMap n).isQuotientMap (torusProj_continuous n) (torusProj_surjective n)
    rw [hquot.continuous_iff]
    have hcomp :
        (fun t => f (Classical.choose (torusProj_surjective n t))) ∘ torusProj n = f := by
      ext x
      have heq := Classical.choose_spec (torusProj_surjective n (torusProj n x))
      obtain ⟨k, hk⟩ := (torusProj_eq_iff x _).mp heq.symm
      change f (Classical.choose (torusProj_surjective n (torusProj n x))) = f x
      rw [hk, hper]
    rw [hcomp]
    exact hf

theorem periodicToTorusCMap_apply {n : ℕ} {α : Type*} [TopologicalSpace α]
    (f : (Fin n → ℝ) → α) (hf : Continuous f) (hper : IsPeriodicZ f) (x : Fin n → ℝ) :
    periodicToTorusCMap f hf hper (torusProj n x) = f x := by
  change f (Classical.choose (torusProj_surjective n (torusProj n x))) = f x
  have heq := Classical.choose_spec (torusProj_surjective n (torusProj n x))
  obtain ⟨k, hk⟩ := (torusProj_eq_iff x _).mp heq.symm
  rw [hk, hper]

/-- `mFourier m (torusProj n x) = torusChar n m x`. -/
theorem mFourier_torusProj (n : ℕ) (m : Freq n) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (torusProj n x) = torusChar n m x := by
  rw [torusChar_eq_prod]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  congr 1; push_cast; ring

/-- Integral over `UnitAddTorus (Fin n)` equals integral over `unitCube n`. -/
theorem integral_unitAddTorus_eq_unitCube {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin n) → E) (hg : Continuous g) :
    ∫ t, g t ∂(torusMeasure n) = ∫ x in unitCube n, g (torusProj n x) := by
  have h1d : Measure.map (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) = (volume : Measure UnitAddCircle) := by
    have h := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rw [zero_add] at h
    exact h.map_eq
  have hmap : Measure.map (torusProj n)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) =
      torusMeasure n := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n =>
        (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun _ (x : ℝ) => (x : UnitAddCircle))
      (fun _ => QuotientAddGroup.continuous_mk.aemeasurable)
    change Measure.map (fun x i => (x i : UnitAddCircle))
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) =
      Measure.pi fun _ : Fin n => (volume : Measure UnitAddCircle)
    rw [h]; congr 1; funext _; exact h1d
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (unitCube n) =
      Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [unitCube, volume_pi, ← Measure.restrict_pi_pi]
  rw [← hmap, ← hmeas,
    MeasureTheory.integral_map (torusProj_continuous n).aemeasurable hg.aestronglyMeasurable]

/-- Fourier coefficient of a descended continuous periodic function equals
`periodicFourierCoeff`. -/
theorem torusFourierCoeff_periodicToTorus {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (hper : IsPeriodicZ f) (m : Freq n) :
    torusFourierCoeff n
      (fun t => (periodicToTorusCMap f hf hper t : ℂ)) m = periodicFourierCoeff n f m := by
  rw [torusFourierCoeff,
    integral_unitAddTorus_eq_unitCube
      (fun t => UnitAddTorus.mFourier (-m) t • (periodicToTorusCMap f hf hper t : ℂ))
      ((UnitAddTorus.mFourier (-m)).continuous.smul
        (Complex.continuous_ofReal.comp (periodicToTorusCMap f hf hper).continuous)),
    periodicFourierCoeff]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
  rw [mFourier_torusProj, periodicToTorusCMap_apply, smul_eq_mul, mul_comm]

/-- A continuous `ℤⁿ`-periodic function with vanishing Fourier coefficients is zero. -/
theorem eq_zero_of_periodicFourierCoeff_eq_zero {n : ℕ} (h : (Fin n → ℝ) → ℝ)
    (hh : Continuous h) (hper : IsPeriodicZ h)
    (hzero : ∀ m : Freq n, periodicFourierCoeff n h m = 0) :
    ∀ x : Fin n → ℝ, h x = 0 := by
  let hT : C(UnitAddTorus (Fin n), ℝ) := periodicToTorusCMap h hh hper
  let hC : C(UnitAddTorus (Fin n), ℂ) :=
    ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ hT
  let hLp : Lp ℂ 2 (torusMeasure n) := ContinuousMap.toLp (E := ℂ) 2 (torusMeasure n) ℂ hC
  have hrepr : (torusFourierBasis n).repr hLp = 0 := by
    apply lp.ext; ext m
    rw [torusFourierBasis_repr, torusFourierCoeff]
    have hcongr : ∫ t, UnitAddTorus.mFourier (-m) t • hLp t ∂(torusMeasure n) =
        ∫ t, UnitAddTorus.mFourier (-m) t • hC t ∂(torusMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (E := ℂ) (𝕜 := ℂ) (torusMeasure n) hC]
        with t ht
      rw [ht]
    rw [hcongr]
    change torusFourierCoeff n (fun t => (hT t : ℂ)) m = 0
    rw [torusFourierCoeff_periodicToTorus h hh hper m]
    exact hzero m
  have hLp_zero : hLp = 0 := (torusFourierBasis n).repr.injective (by simpa using hrepr)
  have hae : (hC : UnitAddTorus (Fin n) → ℂ) =ᵐ[torusMeasure n] 0 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (E := ℂ) (𝕜 := ℂ) (torusMeasure n) hC,
      Lp.ext_iff.mp hLp_zero, Lp.coeFn_zero ℂ 2 (torusMeasure n)] with t h1 h2 h3
    rw [← h1, h2, h3]
  have hC_zero : ∀ t, hC t = 0 := fun t =>
    congrFun (Continuous.ae_eq_iff_eq (torusMeasure n) hC.continuous continuous_const |>.mp hae) t
  intro x
  have hx := hC_zero (torusProj n x)
  change (periodicToTorusCMap h hh hper (torusProj n x) : ℂ) = 0 at hx
  rw [periodicToTorusCMap_apply] at hx
  exact_mod_cast hx

/-- Fourier series of a smooth periodic function converges pointwise back to `f`. -/
theorem sobolevEval_smoothToSobolev {n : ℕ} {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (f : SmoothPeriodic n) (x : Fin n → ℝ) :
    sobolevEval n s (smoothToSobolev n s f) x = f x := by
  let g : (Fin n → ℝ) → ℝ := sobolevEval n s (smoothToSobolev n s f)
  have hg_cont : Continuous g :=
    (sobolevEval_contDiff_and_bound (r := 0) (by linarith) (smoothToSobolev n s f)).1.continuous
  have hg_per : IsPeriodicZ g := sobolevEval_periodic n s _
  have hzero := eq_zero_of_periodicFourierCoeff_eq_zero (fun y => f y - g y)
    (f.continuous.sub hg_cont) (fun y k => by simp [f.periodic y k, hg_per y k])
    (fun m => by
      rw [periodicFourierCoeff]
      have hsub : ∀ y, ((f y - g y : ℝ) : ℂ) * torusChar n (-m) y =
          (f y : ℂ) * torusChar n (-m) y - (g y : ℂ) * torusChar n (-m) y := by
        intro y; simp [sub_mul]
      simp_rw [hsub]
      have hf_int : IntegrableOn (fun y => (f y : ℂ) * torusChar n (-m) y) (unitCube n) volume :=
        (Complex.continuous_ofReal.comp f.continuous |>.mul (contDiff_torusChar n _).continuous)
          |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
          |>.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
      have hg_int : IntegrableOn (fun y => (g y : ℂ) * torusChar n (-m) y) (unitCube n) volume :=
        (Complex.continuous_ofReal.comp hg_cont |>.mul (contDiff_torusChar n _).continuous)
          |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
          |>.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
      rw [integral_sub hf_int hg_int]
      have h1 := sobolevEval_fourier_coeff hs (smoothToSobolev n s f) m
      rw [smoothToSobolev_coeff] at h1
      change periodicFourierCoeff n f m -
        ∫ y in unitCube n, (sobolevEval n s (smoothToSobolev n s f) y : ℂ) *
          torusChar n (-m) y = 0
      rw [h1]; exact sub_self _)
  linarith [hzero x]

/-- Canonical map `SmoothPeriodic n →ₗ[ℝ] AllSobolev n`. -/
def smoothToAllSobolev (n : ℕ) : SmoothPeriodic n →ₗ[ℝ] AllSobolev n where
  toFun f :=
    { atLevel := fun s => smoothToSobolev n s f
      compat := fun _ => by ext m; simp [sobolevEmbed_coeff] }
  map_add' f g := by
    ext s m
    change periodicFourierCoeff n (fun x => f x + g x) m =
      periodicFourierCoeff n f m + periodicFourierCoeff n g m
    rw [periodicFourierCoeff, periodicFourierCoeff, periodicFourierCoeff]
    have hadd : ∀ x, ((f x + g x : ℝ) : ℂ) * torusChar n (-m) x =
        (f x : ℂ) * torusChar n (-m) x + (g x : ℂ) * torusChar n (-m) x := fun x => by
      simp [add_mul]
    simp_rw [hadd]
    exact integral_add
      ((Complex.continuous_ofReal.comp f.continuous |>.mul (contDiff_torusChar n _).continuous)
        |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
        |>.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self))
      ((Complex.continuous_ofReal.comp g.continuous |>.mul (contDiff_torusChar n _).continuous)
        |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
        |>.mono_set (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self))
  map_smul' r f := by
    ext s m
    change periodicFourierCoeff n (fun x => r * f x) m =
      r • periodicFourierCoeff n f m
    rw [periodicFourierCoeff, periodicFourierCoeff, Complex.real_smul, ← integral_const_mul]
    congr 1; ext x; simp [mul_assoc]

/-- Canonical inverse map `AllSobolev n →ₗ[ℝ] SmoothPeriodic n`. -/
def allSobolevToSmooth (n : ℕ) : AllSobolev n →ₗ[ℝ] SmoothPeriodic n where
  toFun u :=
    { toFun := sobolevEval n ((n : ℝ) / 2 + 1) (u.atLevel ((n : ℝ) / 2 + 1))
      smooth := by
        rw [contDiff_infty]
        intro r
        have hlev : sobolevEval n ((n : ℝ) / 2 + 1) (u.atLevel ((n : ℝ) / 2 + 1)) =
            sobolevEval n ((r : ℝ) + (n : ℝ) / 2 + 1)
              (u.atLevel ((r : ℝ) + (n : ℝ) / 2 + 1)) := by
          ext x
          have h := u.compat (by linarith [Nat.cast_nonneg (α := ℝ) r] :
            (n : ℝ) / 2 + 1 ≤ (r : ℝ) + (n : ℝ) / 2 + 1)
          rw [← h, sobolevEval_embed]
        rw [hlev]
        exact (sobolevEval_contDiff_and_bound (r := r) (by linarith) _).1
      periodic := sobolevEval_periodic n _ _ }
  map_add' u v := by
    ext x
    exact sobolevEval_add (by linarith) (u.atLevel _) (v.atLevel _) x
  map_smul' r u := by
    ext x
    change sobolevEval n ((n : ℝ) / 2 + 1) (r • u.atLevel ((n : ℝ) / 2 + 1)) x =
      r * sobolevEval n ((n : ℝ) / 2 + 1) (u.atLevel ((n : ℝ) / 2 + 1)) x
    exact sobolevEval_smul r (u.atLevel _) x

/-- **Characterization of smooth periodic functions**: `C^∞(𝕋ⁿ) ≃ₗ[ℝ] ⋂_{s ∈ ℝ} H^s(𝕋ⁿ)`. -/
def smoothPeriodicEquivAllSobolev (n : ℕ) : SmoothPeriodic n ≃ₗ[ℝ] AllSobolev n :=
  LinearEquiv.ofLinearMap (smoothToAllSobolev n) (allSobolevToSmooth n)
    (by
      apply LinearMap.ext; intro u; ext s m
      simp only [LinearMap.comp_apply, LinearMap.id_apply, smoothToAllSobolev,
        allSobolevToSmooth, LinearMap.coe_mk, AddHom.coe_mk, smoothToSobolev_coeff]
      rw [periodicFourierCoeff, sobolevEval_fourier_coeff (by linarith)]
      have h1 : (u.atLevel ((n : ℝ) / 2 + 1)).coeff m =
          (u.atLevel (max s ((n : ℝ) / 2 + 1))).coeff m := by
        rw [← u.compat (le_max_right s _), sobolevEmbed_coeff]
      have h2 : (u.atLevel s).coeff m =
          (u.atLevel (max s ((n : ℝ) / 2 + 1))).coeff m := by
        rw [← u.compat (le_max_left s _), sobolevEmbed_coeff]
      rw [h1, h2])
    (by
      apply LinearMap.ext; intro f; ext x
      exact sobolevEval_smoothToSobolev (s := (n : ℝ) / 2 + 1) (by linarith) f x)

end BotgeAnalysis2Lean.Flat
