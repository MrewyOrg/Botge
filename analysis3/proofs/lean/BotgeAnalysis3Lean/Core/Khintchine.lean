/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Rademacher–Khintchine inequality and Theorem 0.2

This module formalizes Lemma `lem:holder-subgaussian` and the Rademacher–Khintchine part of
Theorem 0.2 (`thm:book-young-minkowski-khintchine`), together with the combined packaging theorem
`BotgeAnalysis3Lean.Core.thm_young_minkowski_khintchine`:

* `cosh_le_exp_half_sq` and `rademacherAvg_exp_le`: sub-Gaussian moment generating function bound
  for finite Rademacher sums.
* `rademacherAvg_sq_eq`: Rademacher orthogonality `𝔼[|∑ ε_k a_k|²] = ∑ |a_k|²`.
* `khintchineUpperConst`, `khintchineLowerConst`: explicit positive dimension-free constants
  `0 < A_p ≤ B_p < ∞` for all `0 < p < ∞`.
* `khintchine_upper`, `khintchine_lower`, `khintchine_inequality`: two-sided Rademacher–Khintchine
  inequality for all `0 < p < ∞` and finite `a : Fin N → ℂ`.
* `thm_young_minkowski_khintchine`: complete formalization of Theorem 0.2 combining Young's
  convolution inequality on `𝕋ⁿ`, Minkowski's integral inequality on σ-finite spaces, and
  Khintchine's two-sided Rademacher inequality.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace BotgeAnalysis3Lean.Core

/-! ### Rademacher sign space and uniform average -/

/-- Sign map `{false, true} → {-1, +1} ⊂ ℝ`. -/
def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

theorem rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

/-- Finite real Rademacher sum `∑_{k : Fin N} ε_k u_k`. -/
def rademacherSumReal {N : ℕ} (u : Fin N → ℝ) (ε : Fin N → Bool) : ℝ :=
  ∑ k : Fin N, rademacherSign (ε k) * u k

/-- Finite complex Rademacher sum `∑_{k : Fin N} ε_k a_k`. -/
def rademacherSum {N : ℕ} (a : Fin N → ℂ) (ε : Fin N → Bool) : ℂ :=
  ∑ k : Fin N, (rademacherSign (ε k) : ℂ) * a k

theorem rademacherSum_re {N : ℕ} (a : Fin N → ℂ) (ε : Fin N → Bool) :
    (rademacherSum a ε).re = rademacherSumReal (fun k => (a k).re) ε := by
  simp [rademacherSum, rademacherSumReal]

theorem rademacherSum_im {N : ℕ} (a : Fin N → ℂ) (ε : Fin N → Bool) :
    (rademacherSum a ε).im = rademacherSumReal (fun k => (a k).im) ε := by
  simp [rademacherSum, rademacherSumReal]

/-- Uniform average `2^{-N} ∑_{ε ∈ {±1}^N} F(ε)` over Rademacher sign configurations. -/
def rademacherAvg {N : ℕ} (F : (Fin N → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, F ε

theorem rademacherAvg_const {N : ℕ} (c : ℝ) :
    rademacherAvg (N := N) (fun _ => c) = c := by
  unfold rademacherAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0), one_mul]

theorem rademacherAvg_nonneg {N : ℕ} {F : (Fin N → Bool) → ℝ} (hF : ∀ ε, 0 ≤ F ε) :
    0 ≤ rademacherAvg F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => hF ε)

theorem rademacherAvg_mono {N : ℕ} {F G : (Fin N → Bool) → ℝ} (h : ∀ ε, F ε ≤ G ε) :
    rademacherAvg F ≤ rademacherAvg G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε) (by positivity)

theorem rademacherAvg_add {N : ℕ} (F G : (Fin N → Bool) → ℝ) :
    rademacherAvg (fun ε => F ε + G ε) = rademacherAvg F + rademacherAvg G := by
  simp [rademacherAvg, Finset.sum_add_distrib, mul_add]

theorem rademacherAvg_const_mul {N : ℕ} (c : ℝ) (F : (Fin N → Bool) → ℝ) :
    rademacherAvg (fun ε => c * F ε) = c * rademacherAvg F := by
  simp only [rademacherAvg, ← Finset.mul_sum]
  ring

theorem rademacherAvg_prod {N : ℕ} (f : Fin N → Bool → ℝ) :
    rademacherAvg (fun ε => ∏ k : Fin N, f k (ε k)) =
      ∏ k : Fin N, (f k true + f k false) / 2 := by
  unfold rademacherAvg
  have hsum : ∑ ε : Fin N → Bool, ∏ k : Fin N, f k (ε k) =
      ∏ k : Fin N, ∑ b : Bool, f k b :=
    (Fintype.prod_sum f).symm
  have htwo : ((2 : ℝ) ^ N)⁻¹ = ∏ _ : Fin N, (2 : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hsum, htwo, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  ring

/-! ### Sub-Gaussian moment generating function bound (Lemma `lem:holder-subgaussian`) -/

/-- Elementary sub-Gaussian inequality `cosh t ≤ exp (t^2 / 2)` for all `t ∈ ℝ`. -/
theorem cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq t

/-- Sub-Gaussian exponential moment bound for finite real Rademacher sums:
`𝔼[exp(t ∑ ε_k u_k)] ≤ exp(t² (∑ u_k²) / 2)`. -/
theorem rademacherAvg_exp_le {N : ℕ} (u : Fin N → ℝ) (t : ℝ) :
    rademacherAvg (fun ε => Real.exp (t * rademacherSumReal u ε)) ≤
      Real.exp (t ^ 2 * (∑ k : Fin N, u k ^ 2) / 2) := by
  have hprod : (fun ε : Fin N → Bool => Real.exp (t * rademacherSumReal u ε)) =
      fun ε => ∏ k : Fin N, Real.exp (t * (rademacherSign (ε k) * u k)) := by
    ext ε
    rw [rademacherSumReal, Finset.mul_sum, Real.exp_sum]
  rw [hprod, rademacherAvg_prod (f := fun k b => Real.exp (t * (rademacherSign b * u k)))]
  have hcosh : ∀ k : Fin N,
      (Real.exp (t * (rademacherSign true * u k)) +
        Real.exp (t * (rademacherSign false * u k))) / 2 = Real.cosh (t * u k) := fun k => by
    simp only [rademacherSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, mul_neg,
      Real.cosh_eq]
  simp_rw [hcosh]
  calc
    ∏ k : Fin N, Real.cosh (t * u k)
        ≤ ∏ k : Fin N, Real.exp ((t * u k) ^ 2 / 2) := by
          gcongr with k
          exact cosh_le_exp_half_sq (t * u k)
    _ = Real.exp (∑ k : Fin N, (t * u k) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ k : Fin N, u k ^ 2) / 2) := by
          congr 1
          rw [← Finset.sum_div, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring

/-- Lemma `lem:holder-subgaussian`: generalized three-factor Hölder inequality together with
`cosh t ≤ exp(t²/2)` and the Rademacher exponential moment bound. -/
theorem lem_holder_subgaussian :
    (∀ {α : Type*} [MeasurableSpace α] {μ : Measure α}
      {g₁ g₂ g₃ : α → ℝ≥0∞},
      AEMeasurable g₁ μ → AEMeasurable g₂ μ → AEMeasurable g₃ μ →
      ∀ {α₁ α₂ α₃ : ℝ}, 0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
      ∫⁻ x, g₁ x * g₂ x * g₃ x ∂μ ≤
        (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
        (∫⁻ x, g₂ x ^ (1 / α₂) ∂μ) ^ α₂ *
        (∫⁻ x, g₃ x ^ (1 / α₃) ∂μ) ^ α₃) ∧
    (∀ t : ℝ, Real.cosh t ≤ Real.exp (t ^ 2 / 2)) ∧
    (∀ {N : ℕ} (u : Fin N → ℝ) (t : ℝ),
      rademacherAvg (fun ε => Real.exp (t * rademacherSumReal u ε)) ≤
        Real.exp (t ^ 2 * (∑ k : Fin N, u k ^ 2) / 2)) :=
  ⟨fun {_ _ _ _ _ _} hg₁ hg₂ hg₃ {_ _ _} hα₁ hα₂ hα₃ hsum =>
    lintegral_mul3_le_rpow hg₁ hg₂ hg₃ hα₁ hα₂ hα₃ hsum,
   cosh_le_exp_half_sq,
   fun u t => rademacherAvg_exp_le u t⟩

/-! ### Rademacher orthogonality (`p = 2` identity) -/

private def flipAt {N : ℕ} (j : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ε := Function.update ε j (!ε j)
  invFun ε := Function.update ε j (!ε j)
  left_inv ε := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  right_inv ε := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]

theorem rademacherAvg_sign_mul_eq_zero {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    rademacherAvg (fun ε : Fin N → Bool => rademacherSign (ε j) * rademacherSign (ε k)) = 0 := by
  unfold rademacherAvg
  have hneg :
      (∑ ε : Fin N → Bool, rademacherSign (ε j) * rademacherSign (ε k)) =
      -(∑ ε : Fin N → Bool, rademacherSign (ε j) * rademacherSign (ε k)) := by
    conv_lhs => rw [← Equiv.sum_comp (flipAt j)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [flipAt, Equiv.coe_fn_mk, Function.update_self,
      Function.update_of_ne hjk.symm, rademacherSign_not, neg_mul]
  have hzero : (∑ ε : Fin N → Bool, rademacherSign (ε j) * rademacherSign (ε k)) = 0 := by
    linarith
  rw [hzero, mul_zero]

theorem rademacherAvg_real_sq_eq {N : ℕ} (u : Fin N → ℝ) :
    rademacherAvg (fun ε => rademacherSumReal u ε ^ 2) = ∑ k : Fin N, u k ^ 2 := by
  have hexp : ∀ ε : Fin N → Bool,
      rademacherSumReal u ε ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N,
          rademacherSign (ε j) * rademacherSign (ε k) * (u j * u k) := fun ε => by
    rw [sq, rademacherSumReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  unfold rademacherAvg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · have hdiag : ∀ ε : Fin N → Bool,
        rademacherSign (ε j) * rademacherSign (ε j) * (u j * u j) = u j ^ 2 := fun ε => by
      rw [← sq, rademacherSign_sq, one_mul, sq]
    simp_rw [hdiag]
    change rademacherAvg (fun _ : Fin N → Bool => u j ^ 2) = u j ^ 2
    exact rademacherAvg_const _
  · intro k _ hkj
    have hpull : ((2 : ℝ) ^ N)⁻¹ *
        ∑ ε : Fin N → Bool, rademacherSign (ε j) * rademacherSign (ε k) * (u j * u k) =
        rademacherAvg (fun ε => rademacherSign (ε j) * rademacherSign (ε k)) * (u j * u k) := by
      unfold rademacherAvg
      rw [← Finset.sum_mul, mul_assoc]
    rw [hpull, rademacherAvg_sign_mul_eq_zero hkj.symm, zero_mul]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Exact `L²` Rademacher orthogonality identity:
`𝔼[‖∑_{k : Fin N} ε_k a_k‖²] = ∑_{k : Fin N} ‖a_k‖²`. -/
theorem rademacherAvg_sq_eq {N : ℕ} (a : Fin N → ℂ) :
    rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ 2) = ∑ k : Fin N, ‖a k‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp_rw [hnorm, rademacherSum_re, rademacherSum_im]
  rw [rademacherAvg_add, rademacherAvg_real_sq_eq, rademacherAvg_real_sq_eq,
    ← Finset.sum_add_distrib]

/-! ### Sub-Gaussian tail bound and `Lᵖ` upper bound for Rademacher sums -/

/-- Uniform probability measure on the finite sign cube `Fin N → Bool`. -/
def rademacherMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  ((2 : ℝ≥0∞) ^ N)⁻¹ • Measure.count

private theorem rademacherMeasure_lintegral {N : ℕ} (F : (Fin N → Bool) → ℝ≥0∞) :
    ∫⁻ ε, F ε ∂(rademacherMeasure N) = ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε : Fin N → Bool, F ε := by
  rw [rademacherMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_count,
    tsum_fintype]

private theorem rademacherMeasure_ofReal_avg {N : ℕ} {F : (Fin N → Bool) → ℝ}
    (hF : ∀ ε, 0 ≤ F ε) :
    ∫⁻ ε, ENNReal.ofReal (F ε) ∂(rademacherMeasure N) = ENNReal.ofReal (rademacherAvg F) := by
  rw [rademacherMeasure_lintegral, rademacherAvg,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N),
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun ε _ => hF ε)]

private theorem rademacherMeasure_tail_le {N : ℕ} (u : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hσ_sq : ∑ k : Fin N, u k ^ 2 = σ ^ 2) {lam : ℝ} (hlam : 0 < lam) :
    rademacherMeasure N {ε | lam < |rademacherSumReal u ε|} ≤
      ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) := by
  set t : ℝ := lam / σ ^ 2
  have ht : 0 < t := div_pos hlam (sq_pos_of_pos hσ)
  have hmarkov : ∀ s : ℝ, 0 < s → ∀ v : Fin N → ℝ, (∑ k : Fin N, v k ^ 2 = σ ^ 2) →
      rademacherMeasure N {ε | lam < rademacherSumReal v ε} ≤
        ENNReal.ofReal (Real.exp (-s * lam) * Real.exp (s ^ 2 * σ ^ 2 / 2)) := by
    intro s hs v hv
    have hle : rademacherMeasure N {ε | lam < rademacherSumReal v ε} ≤
        ENNReal.ofReal (Real.exp (-s * lam) *
          rademacherAvg (fun ε => Real.exp (s * rademacherSumReal v ε))) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← rademacherMeasure_ofReal_avg (fun ε => by positivity),
        ← lintegral_const_mul' (ENNReal.ofReal (Real.exp (-s * lam))) _ ENNReal.ofReal_ne_top]
      have hset : rademacherMeasure N {ε | lam < rademacherSumReal v ε} =
          ∫⁻ ε, ({ε | lam < rademacherSumReal v ε}).indicator (1 : (Fin N → Bool) → ℝ≥0∞) ε
            ∂(rademacherMeasure N) := by
        rw [lintegral_indicator .of_discrete, Pi.one_def, lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      rw [hset]
      refine lintegral_mono fun ε => ?_
      by_cases hε : ε ∈ {ε | lam < rademacherSumReal v ε}
      · rw [indicator_of_mem hε, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        have hlt : lam < rademacherSumReal v ε := hε
        have h1 : (1 : ℝ) ≤ Real.exp (-s * lam + s * rademacherSumReal v ε) :=
          Real.one_le_exp (by nlinarith)
        exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1
      · rw [indicator_of_notMem hε]
        exact zero_le
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (by simpa [hv] using rademacherAvg_exp_le v s) (Real.exp_pos _).le
  have hsub : {ε : Fin N → Bool | lam < |rademacherSumReal u ε|} ⊆
      {ε | lam < rademacherSumReal u ε} ∪ {ε | lam < rademacherSumReal (-u) ε} := by
    intro ε hε
    simp only [mem_ofPred_eq, mem_union, lt_abs] at hε ⊢
    rcases hε with hpos | hneg
    · exact Or.inl hpos
    · refine Or.inr ?_
      have : rademacherSumReal (-u) ε = -rademacherSumReal u ε := by
        simp [rademacherSumReal, Finset.sum_neg_distrib]
      linarith
  have hneg_sq : ∑ k : Fin N, (-u) k ^ 2 = σ ^ 2 := by
    simpa [Pi.neg_apply, neg_sq] using hσ_sq
  have hexp_eq : Real.exp (-t * lam) * Real.exp (t ^ 2 * σ ^ 2 / 2) =
      Real.exp (-lam ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [t]
    field_simp
    ring
  calc
    rademacherMeasure N {ε | lam < |rademacherSumReal u ε|}
        ≤ rademacherMeasure N ({ε | lam < rademacherSumReal u ε} ∪
            {ε | lam < rademacherSumReal (-u) ε}) := measure_mono hsub
    _ ≤ rademacherMeasure N {ε | lam < rademacherSumReal u ε} +
          rademacherMeasure N {ε | lam < rademacherSumReal (-u) ε} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-lam ^ 2 / (2 * σ ^ 2))) +
          ENNReal.ofReal (Real.exp (-lam ^ 2 / (2 * σ ^ 2))) := by
          gcongr
          · simpa only [hexp_eq] using hmarkov t ht u hσ_sq
          · simpa only [hexp_eq] using hmarkov t ht (-u) hneg_sq
    _ = ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          congr 1
          ring

private theorem rademacherAvg_real_rpow_le {N : ℕ} (u : Fin N → ℝ) {p : ℝ} (hp : 0 < p) :
    rademacherAvg (fun ε => |rademacherSumReal u ε| ^ p) ≤
      p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * (∑ k : Fin N, u k ^ 2) ^ (p / 2) := by
  set S2 : ℝ := ∑ k : Fin N, u k ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
  rcases eq_or_lt_of_le hS2_nn with hS2_zero | hS2_pos
  · have hu0 : ∀ k, u k = 0 := fun k => by
      have hsq : u k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp hS2_zero.symm k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq
    have hsum0 : ∀ ε, |rademacherSumReal u ε| ^ p = 0 := fun ε => by
      simp [rademacherSumReal, hu0, Real.zero_rpow hp.ne']
    simp_rw [hsum0, rademacherAvg_const, ← hS2_zero, Real.zero_rpow (half_pos hp).ne', mul_zero,
      le_rfl]
  set σ : ℝ := Real.sqrt S2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hS2_pos
  have hσ_sq : S2 = σ ^ 2 := (Real.sq_sqrt hS2_nn).symm
  have hcalc_int :
      ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ (2 : ℝ)) =
        (2 * σ ^ 2) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2) := by
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := p - 1)
      (b := (2 * σ ^ 2)⁻¹) two_pos (by linarith) (by positivity)
    rw [hval]
    have hbase : ((2 * σ ^ 2)⁻¹) ^ (-(p - 1 + 1) / 2) = (2 * σ ^ 2) ^ (p / 2) := by
      have h1 : -(p - 1 + 1) / 2 = -(p / 2) := by ring
      rw [h1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    rw [hbase, sub_add_cancel]
  have hint_pos :
      0 < ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ (2 : ℝ)) := by
    rw [hcalc_int]
    have hG : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
    positivity
  have hint_on : IntegrableOn
      (fun x : ℝ => x ^ (p - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ (2 : ℝ))) (Ioi 0) := by
    by_contra hni
    rw [integral_undef hni] at hint_pos
    exact lt_irrefl 0 hint_pos
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul (rademacherMeasure N)
    (f := fun ε => |rademacherSumReal u ε|)
    (Eventually.of_forall fun ε => abs_nonneg _)
    (Measurable.of_discrete.aemeasurable) hp
  have henn :
      ENNReal.ofReal (rademacherAvg (fun ε => |rademacherSumReal u ε| ^ p)) ≤
        ENNReal.ofReal (p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2)) := by
    rw [← rademacherMeasure_ofReal_avg (fun ε => Real.rpow_nonneg (abs_nonneg _) p), hlayer]
    have hstep :
        ∫⁻ lam in Ioi (0 : ℝ),
          rademacherMeasure N {ε | lam < |rademacherSumReal u ε|} *
            ENNReal.ofReal (lam ^ (p - 1)) ≤
        ENNReal.ofReal (2 * ((2 * σ ^ 2) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2))) := by
      calc
        ∫⁻ lam in Ioi (0 : ℝ),
            rademacherMeasure N {ε | lam < |rademacherSumReal u ε|} *
              ENNReal.ofReal (lam ^ (p - 1))
            ≤ ∫⁻ lam in Ioi (0 : ℝ),
                ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) *
                  ENNReal.ofReal (lam ^ (p - 1)) := by
              refine setLIntegral_mono_ae' measurableSet_Ioi ?_
              refine Eventually.of_forall fun lam hlam => ?_
              have htail := rademacherMeasure_tail_le u hσ_pos hσ_sq hlam
              gcongr
        _ = ∫⁻ lam in Ioi (0 : ℝ),
              ENNReal.ofReal (2 * (lam ^ (p - 1) *
                Real.exp (-(2 * σ ^ 2)⁻¹ * lam ^ (2 : ℝ)))) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.rpow_two]
              have hexp : -lam ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * lam ^ 2 := by ring
              rw [hexp]
              ring
        _ = ENNReal.ofReal (∫ lam in Ioi (0 : ℝ),
              2 * (lam ^ (p - 1) * Real.exp (-(2 * σ ^ 2)⁻¹ * lam ^ (2 : ℝ)))) := by
              symm
              refine ofReal_integral_eq_lintegral_ofReal (hint_on.const_mul 2) ?_
              refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
              refine Eventually.of_forall fun lam hlam => ?_
              have hlp : 0 ≤ lam ^ (p - 1) := Real.rpow_nonneg (le_of_lt hlam) _
              positivity
        _ = ENNReal.ofReal (2 * ((2 * σ ^ 2) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2))) := by
              rw [integral_const_mul, hcalc_int]
    calc
      ENNReal.ofReal p *
          ∫⁻ lam in Ioi (0 : ℝ),
            rademacherMeasure N {ε | lam < |rademacherSumReal u ε|} *
              ENNReal.ofReal (lam ^ (p - 1))
          ≤ ENNReal.ofReal p *
              ENNReal.ofReal (2 * ((2 * σ ^ 2) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2))) := by
            gcongr
      _ = ENNReal.ofReal (p * (2 * ((2 * σ ^ 2) ^ (p / 2) * (1 / 2) * Real.Gamma (p / 2)))) :=
            (ENNReal.ofReal_mul hp.le).symm
      _ = ENNReal.ofReal (p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2)) := by
            congr 1
            rw [← hσ_sq, Real.mul_rpow (by positivity) hS2_nn]
            ring
  have hG_nn : 0 ≤ Real.Gamma (p / 2) := (Real.Gamma_pos_of_pos (half_pos hp)).le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn

/-! ### Explicit Khintchine constants and two-sided inequality -/

/-- Explicit upper Khintchine constant `B_p ≥ 1` for `0 < p < ∞`, independent of dimension `N`. -/
def khintchineUpperConst (p : ℝ) : ℝ :=
  max 1 ((2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) ^ (1 / p))

/-- Explicit lower Khintchine constant `0 < A_p ≤ 1` for `0 < p < ∞`, independent of `N`. -/
def khintchineLowerConst (p : ℝ) : ℝ :=
  if 2 ≤ p then 1 else (khintchineUpperConst 4) ^ (-(2 * (2 - p) / p))

theorem one_le_khintchineUpperConst (p : ℝ) : 1 ≤ khintchineUpperConst p :=
  le_max_left _ _

theorem khintchineUpperConst_pos (p : ℝ) : 0 < khintchineUpperConst p :=
  zero_lt_one.trans_le (one_le_khintchineUpperConst p)

theorem khintchineLowerConst_pos {p : ℝ} (_hp : 0 < p) : 0 < khintchineLowerConst p := by
  unfold khintchineLowerConst
  split_ifs
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (khintchineUpperConst_pos 4) _

theorem khintchineLowerConst_le_one {p : ℝ} (hp : 0 < p) : khintchineLowerConst p ≤ 1 := by
  unfold khintchineLowerConst
  split_ifs with h2
  · exact le_rfl
  · push Not at h2
    have hexp : -(2 * (2 - p) / p) ≤ 0 := by
      have : 0 < 2 * (2 - p) / p := div_pos (by linarith) hp
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_khintchineUpperConst 4) hexp

theorem khintchineLowerConst_le_upper {p : ℝ} (hp : 0 < p) :
    khintchineLowerConst p ≤ khintchineUpperConst p :=
  (khintchineLowerConst_le_one hp).trans (one_le_khintchineUpperConst p)

/-- Upper Khintchine inequality for all `0 < p < ∞` and finite `a : Fin N → ℂ`. -/
theorem khintchine_upper {p : ℝ} (hp : 0 < p) {N : ℕ} (a : Fin N → ℂ) :
    (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) ≤
      khintchineUpperConst p * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  set S2 : ℝ := ∑ k : Fin N, ‖a k‖ ^ 2
  set u : Fin N → ℝ := fun k => (a k).re
  set v : Fin N → ℝ := fun k => (a k).im
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hu_le : ∑ k : Fin N, u k ^ 2 ≤ S2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h := Complex.abs_re_le_norm (a k)
    have hsq : |u k| ^ 2 ≤ ‖a k‖ ^ 2 := by nlinarith [abs_nonneg (u k), norm_nonneg (a k)]
    simpa [sq_abs] using hsq
  have hv_le : ∑ k : Fin N, v k ^ 2 ≤ S2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h := Complex.abs_im_le_norm (a k)
    have hsq : |v k| ^ 2 ≤ ‖a k‖ ^ 2 := by nlinarith [abs_nonneg (v k), norm_nonneg (a k)]
    simpa [sq_abs] using hsq
  have hpt : ∀ ε : Fin N → Bool,
      ‖rademacherSum a ε‖ ^ p ≤
        (2 : ℝ) ^ p * (|rademacherSumReal u ε| ^ p + |rademacherSumReal v ε| ^ p) := fun ε => by
    have htri : ‖rademacherSum a ε‖ ≤ |rademacherSumReal u ε| + |rademacherSumReal v ε| := by
      have h1 : ‖rademacherSum a ε‖ ≤ |(rademacherSum a ε).re| + |(rademacherSum a ε).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      simpa only [rademacherSum_re, rademacherSum_im] using h1
    have hmax : |rademacherSumReal u ε| + |rademacherSumReal v ε| ≤
        2 * max |rademacherSumReal u ε| |rademacherSumReal v ε| := by
      linarith [le_max_left |rademacherSumReal u ε| |rademacherSumReal v ε|,
        le_max_right |rademacherSumReal u ε| |rademacherSumReal v ε|]
    have hmax_nn : 0 ≤ max |rademacherSumReal u ε| |rademacherSumReal v ε| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    calc
      ‖rademacherSum a ε‖ ^ p
          ≤ (2 * max |rademacherSumReal u ε| |rademacherSumReal v ε|) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (htri.trans hmax) hp.le
      _ = (2 : ℝ) ^ p * (max |rademacherSumReal u ε| |rademacherSumReal v ε|) ^ p :=
            Real.mul_rpow (by positivity) hmax_nn
      _ ≤ (2 : ℝ) ^ p * (|rademacherSumReal u ε| ^ p + |rademacherSumReal v ε| ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |rademacherSumReal u ε| |rademacherSumReal v ε| with hle | hle
            · rw [max_eq_right hle]
              linarith [Real.rpow_nonneg (abs_nonneg (rademacherSumReal u ε)) p]
            · rw [max_eq_left hle]
              linarith [Real.rpow_nonneg (abs_nonneg (rademacherSumReal v ε)) p]
  have hG_pos : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
  have hmoment : rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p) ≤
      (2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) * S2 ^ (p / 2) := by
    calc
      rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)
          ≤ rademacherAvg (fun ε =>
              (2 : ℝ) ^ p * (|rademacherSumReal u ε| ^ p + |rademacherSumReal v ε| ^ p)) :=
            rademacherAvg_mono hpt
      _ = (2 : ℝ) ^ p * (rademacherAvg (fun ε => |rademacherSumReal u ε| ^ p) +
            rademacherAvg (fun ε => |rademacherSumReal v ε| ^ p)) := by
            rw [rademacherAvg_const_mul, rademacherAvg_add]
      _ ≤ (2 : ℝ) ^ p *
            (p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * (∑ k, u k ^ 2) ^ (p / 2) +
             p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * (∑ k, v k ^ 2) ^ (p / 2)) := by
            gcongr
            · exact rademacherAvg_real_rpow_le u hp
            · exact rademacherAvg_real_rpow_le v hp
      _ ≤ (2 : ℝ) ^ p *
            (p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2) +
             p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2)) := by
            have hc : 0 ≤ p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) := by positivity
            gcongr
      _ = (2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) * S2 ^ (p / 2) := by
            have hpow2 : (2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ (p + 1 + p / 2) := by
              rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
            calc
              (2 : ℝ) ^ p *
                  (p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2) +
                   p * (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) * S2 ^ (p / 2))
                  = ((2 : ℝ) ^ p * 2 * (2 : ℝ) ^ (p / 2)) * p * Real.Gamma (p / 2) *
                      S2 ^ (p / 2) := by ring
              _ = (2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) * S2 ^ (p / 2) := by
                    rw [hpow2]
  have havg_nn : 0 ≤ rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p) :=
    rademacherAvg_nonneg fun ε => Real.rpow_nonneg (norm_nonneg _) p
  have hC_nn : 0 ≤ (2 : ℝ) ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2) := by positivity
  calc
    (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p)
        ≤ ((2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) * S2 ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow havg_nn hmoment (one_div_nonneg.mpr hp.le)
    _ = ((2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) ^ (1 / p)) *
          (S2 ^ (p / 2)) ^ (1 / p) := Real.mul_rpow hC_nn (Real.rpow_nonneg hS2_nn _)
    _ = ((2 ^ (p + 1 + p / 2) * p * Real.Gamma (p / 2)) ^ (1 / p)) * S2 ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hS2_nn]
          congr 2
          field_simp
    _ ≤ khintchineUpperConst p * S2 ^ ((1 : ℝ) / 2) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hS2_nn _)

/-- Lower Khintchine inequality for all `0 < p < ∞` and finite `a : Fin N → ℂ`. -/
theorem khintchine_lower {p : ℝ} (hp : 0 < p) {N : ℕ} (a : Fin N → ℂ) :
    khintchineLowerConst p * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) := by
  set S2 : ℝ := ∑ k : Fin N, ‖a k‖ ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have havg_nn : 0 ≤ rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p) :=
    rademacherAvg_nonneg fun ε => Real.rpow_nonneg (norm_nonneg _) p
  have hw_pos : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
  by_cases h2 : 2 ≤ p
  · simp only [khintchineLowerConst, h2, ↓reduceIte, one_mul]
    rcases eq_or_lt_of_le h2 with rfl | h2lt
    · dsimp only [S2]
      rw [← rademacherAvg_sq_eq a]
      have : ∀ ε : Fin N → Bool, ‖rademacherSum a ε‖ ^ (2 : ℝ) = ‖rademacherSum a ε‖ ^ 2 :=
        fun ε => Real.rpow_two _
      simp_rw [this]
      exact le_rfl
    · set r : ℝ := p / 2
      have hr : 1 < r := (one_lt_div two_pos).mpr h2lt
      have hrconj : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hr'_pos : 0 < r.conjExponent := hrconj.symm.pos
      have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
        (f := fun ε : Fin N → Bool => (((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * ‖rademacherSum a ε‖ ^ 2)
        (g := fun _ : Fin N → Bool => (((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent)) hrconj
      have hlhs : ∑ ε : Fin N → Bool,
          (((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * ‖rademacherSum a ε‖ ^ 2 *
            (((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent) = S2 := by
        dsimp only [S2]
        rw [← rademacherAvg_sq_eq a, rademacherAvg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        have hw : (((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * (((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent) =
            ((2 : ℝ) ^ N)⁻¹ := by
          rw [← Real.rpow_add hw_pos, one_div, one_div, hrconj.inv_add_inv_eq_one, Real.rpow_one]
        calc
          (((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * ‖rademacherSum a ε‖ ^ 2 *
              (((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent)
              = ((((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * (((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent)) *
                  ‖rademacherSum a ε‖ ^ 2 := by ring
          _ = ((2 : ℝ) ^ N)⁻¹ * ‖rademacherSum a ε‖ ^ 2 := by rw [hw]
      have hterm1 : (∑ ε : Fin N → Bool,
          |(((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * ‖rademacherSum a ε‖ ^ 2| ^ r) ^ (1 / r) =
          (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (2 / p) := by
        have h1 : ∀ ε : Fin N → Bool,
            |(((2 : ℝ) ^ N)⁻¹) ^ (1 / r) * ‖rademacherSum a ε‖ ^ 2| ^ r =
              ((2 : ℝ) ^ N)⁻¹ * ‖rademacherSum a ε‖ ^ p := fun ε => by
          rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (sq_nonneg _),
            ← Real.rpow_mul hw_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one,
            ← Real.rpow_natCast ‖rademacherSum a ε‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 2
          simp only [r, Nat.cast_ofNat]
          ring
        simp_rw [h1]
        rw [← Finset.mul_sum]
        change (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / r) = _
        congr 1
        dsimp only [r]
        field_simp
      have hterm2 : (∑ _ : Fin N → Bool,
          |(((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent)| ^ r.conjExponent) ^ (1 / r.conjExponent) =
          1 := by
        have h1 : |(((2 : ℝ) ^ N)⁻¹) ^ (1 / r.conjExponent)| ^ r.conjExponent =
            ((2 : ℝ) ^ N)⁻¹ := by
          rw [abs_of_nonneg (by positivity), ← Real.rpow_mul hw_pos.le,
            one_div_mul_cancel hr'_pos.ne', Real.rpow_one]
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0), Real.one_rpow]
      rw [hlhs, hterm1, hterm2, mul_one] at hholder
      calc
        S2 ^ ((1 : ℝ) / 2)
            ≤ ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (2 / p)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hS2_nn hholder (by positivity)
        _ = (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) := by
              rw [← Real.rpow_mul havg_nn]
              congr 1
              field_simp
  · -- Case 0 < p < 2
    simp only [khintchineLowerConst, h2, ↓reduceIte]
    push Not at h2
    rcases eq_or_lt_of_le hS2_nn with hS2_zero | hS2_pos
    · rw [← hS2_zero, Real.zero_rpow (by positivity), mul_zero]
      exact Real.rpow_nonneg havg_nn _
    set θ : ℝ := 2 / (4 - p)
    have h4mp : 0 < 4 - p := by linarith
    have hθ_pos : 0 < θ := div_pos two_pos h4mp
    have h1mθ_pos : 0 < 1 - θ := by
      have : θ < 1 := (div_lt_one h4mp).mpr (by linarith)
      linarith
    have hrconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
      refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ_pos).mpr (by linarith), ?_⟩
      simp only [one_div, inv_inv]
      ring
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (f := fun ε : Fin N → Bool =>
        (((2 : ℝ) ^ N)⁻¹) ^ θ * ‖rademacherSum a ε‖ ^ (θ * p))
      (g := fun ε : Fin N → Bool =>
        (((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ)))
      hrconj
    have hexp2 : θ * p + 4 * (1 - θ) = 2 := by
      simp only [θ]
      field_simp
      ring
    have hlhs : ∑ ε : Fin N → Bool,
        (((2 : ℝ) ^ N)⁻¹) ^ θ * ‖rademacherSum a ε‖ ^ (θ * p) *
          ((((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ))) = S2 := by
      dsimp only [S2]
      rw [← rademacherAvg_sq_eq a, rademacherAvg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hw : (((2 : ℝ) ^ N)⁻¹) ^ θ * (((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) = ((2 : ℝ) ^ N)⁻¹ := by
        rw [← Real.rpow_add hw_pos, add_sub_cancel, Real.rpow_one]
      have hn : ‖rademacherSum a ε‖ ^ (θ * p) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ)) =
          ‖rademacherSum a ε‖ ^ 2 := by
        by_cases h0 : ‖rademacherSum a ε‖ = 0
        · rw [h0, Real.zero_rpow (mul_pos hθ_pos hp).ne', zero_mul, zero_pow two_ne_zero]
        · have hpos : 0 < ‖rademacherSum a ε‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [← Real.rpow_add hpos, hexp2, Real.rpow_two]
      calc
        (((2 : ℝ) ^ N)⁻¹) ^ θ * ‖rademacherSum a ε‖ ^ (θ * p) *
            ((((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ)))
            = ((((2 : ℝ) ^ N)⁻¹) ^ θ * (((2 : ℝ) ^ N)⁻¹) ^ (1 - θ)) *
                (‖rademacherSum a ε‖ ^ (θ * p) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ))) := by ring
        _ = ((2 : ℝ) ^ N)⁻¹ * ‖rademacherSum a ε‖ ^ 2 := by rw [hw, hn]
    have hterm1 : (∑ ε : Fin N → Bool,
        |(((2 : ℝ) ^ N)⁻¹) ^ θ * ‖rademacherSum a ε‖ ^ (θ * p)| ^ (1 / θ)) ^ (1 / (1 / θ)) =
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ := by
      have h1 : ∀ ε : Fin N → Bool,
          |(((2 : ℝ) ^ N)⁻¹) ^ θ * ‖rademacherSum a ε‖ ^ (θ * p)| ^ (1 / θ) =
            ((2 : ℝ) ^ N)⁻¹ * ‖rademacherSum a ε‖ ^ p := fun ε => by
        rw [abs_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hw_pos.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        field_simp
      simp_rw [h1]
      rw [← Finset.mul_sum, one_div_one_div]
      rfl
    have hterm2 : (∑ ε : Fin N → Bool,
        |(((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ))| ^ (1 / (1 - θ))) ^
          (1 / (1 / (1 - θ))) =
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ))) ^ (1 - θ) := by
      have h1 : ∀ ε : Fin N → Bool,
          |(((2 : ℝ) ^ N)⁻¹) ^ (1 - θ) * ‖rademacherSum a ε‖ ^ (4 * (1 - θ))| ^ (1 / (1 - θ)) =
            ((2 : ℝ) ^ N)⁻¹ * ‖rademacherSum a ε‖ ^ (4 : ℝ) := fun ε => by
        rw [abs_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hw_pos.le, mul_one_div_cancel h1mθ_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        field_simp
      simp_rw [h1]
      rw [← Finset.mul_sum, one_div_one_div]
      rfl
    rw [hlhs, hterm1, hterm2] at hholder
    have hB4 : rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ)) ≤
        (khintchineUpperConst 4 * S2 ^ ((1 : ℝ) / 2)) ^ (4 : ℝ) := by
      have h4 := khintchine_upper (p := (4 : ℝ)) (by norm_num) a
      have havg4_nn : 0 ≤ rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ)) :=
        rademacherAvg_nonneg fun ε => Real.rpow_nonneg (norm_nonneg _) _
      calc
        rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ))
            = ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ))) ^ ((1 : ℝ) / 4)) ^
                (4 : ℝ) := by
              rw [← Real.rpow_mul havg4_nn]; norm_num
        _ ≤ (khintchineUpperConst 4 * S2 ^ ((1 : ℝ) / 2)) ^ (4 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg havg4_nn _) h4 (by norm_num)
    have hcomb : S2 ≤
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ *
          (khintchineUpperConst 4 ^ (4 * (1 - θ)) * S2 ^ (2 * (1 - θ))) := by
      refine hholder.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg havg_nn _))
      calc
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ (4 : ℝ))) ^ (1 - θ)
            ≤ ((khintchineUpperConst 4 * S2 ^ ((1 : ℝ) / 2)) ^ (4 : ℝ)) ^ (1 - θ) :=
              Real.rpow_le_rpow (rademacherAvg_nonneg fun ε => Real.rpow_nonneg (norm_nonneg _) _)
                hB4 h1mθ_pos.le
        _ = (khintchineUpperConst 4 * S2 ^ ((1 : ℝ) / 2)) ^ (4 * (1 - θ)) := by
              rw [← Real.rpow_mul (mul_nonneg (khintchineUpperConst_pos 4).le
                (Real.rpow_nonneg hS2_nn _))]
        _ = khintchineUpperConst 4 ^ (4 * (1 - θ)) * (S2 ^ ((1 : ℝ) / 2)) ^ (4 * (1 - θ)) :=
              Real.mul_rpow (khintchineUpperConst_pos 4).le (Real.rpow_nonneg hS2_nn _)
        _ = khintchineUpperConst 4 ^ (4 * (1 - θ)) * S2 ^ (2 * (1 - θ)) := by
              rw [← Real.rpow_mul hS2_nn]
              congr 2; ring
    have hB4_pos : 0 < khintchineUpperConst 4 := khintchineUpperConst_pos 4
    have hS2_split : S2 = S2 ^ (θ * p / 2) * S2 ^ (2 * (1 - θ)) := by
      rw [← Real.rpow_add hS2_pos]
      have : θ * p / 2 + 2 * (1 - θ) = 1 := by linarith
      rw [this, Real.rpow_one]
    have hdiv : S2 ^ (θ * p / 2) ≤
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ *
          khintchineUpperConst 4 ^ (4 * (1 - θ)) := by
      have hpos_factor : 0 < S2 ^ (2 * (1 - θ)) := Real.rpow_pos_of_pos hS2_pos _
      conv_lhs at hcomb => rw [hS2_split]
      have hcomb' : S2 ^ (θ * p / 2) * S2 ^ (2 * (1 - θ)) ≤
          ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ *
            khintchineUpperConst 4 ^ (4 * (1 - θ))) * S2 ^ (2 * (1 - θ)) := by
        linarith
      exact le_of_mul_le_mul_right hcomb' hpos_factor
    have hraise : (S2 ^ (θ * p / 2)) ^ (1 / (θ * p)) ≤
        ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ *
          khintchineUpperConst 4 ^ (4 * (1 - θ))) ^ (1 / (θ * p)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hS2_nn _) hdiv
        (one_div_nonneg.mpr (mul_pos hθ_pos hp).le)
    have hlhs_r : (S2 ^ (θ * p / 2)) ^ (1 / (θ * p)) = S2 ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_mul hS2_nn]
      congr 1
      have hne : θ * p ≠ 0 := (mul_pos hθ_pos hp).ne'
      field_simp
    have hrhs_r :
        ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ θ *
          khintchineUpperConst 4 ^ (4 * (1 - θ))) ^ (1 / (θ * p)) =
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) *
          khintchineUpperConst 4 ^ (2 * (2 - p) / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg havg_nn _) (Real.rpow_nonneg hB4_pos.le _),
        ← Real.rpow_mul havg_nn, ← Real.rpow_mul hB4_pos.le]
      have e1 : θ * (1 / (θ * p)) = 1 / p := by
        have hne1 : θ ≠ 0 := hθ_pos.ne'
        have hne2 : p ≠ 0 := hp.ne'
        field_simp
      have e2 : 4 * (1 - θ) * (1 / (θ * p)) = 2 * (2 - p) / p := by
        simp only [θ]
        field_simp
        ring
      rw [e1, e2]
    rw [hlhs_r, hrhs_r] at hraise
    have hmul := mul_le_mul_of_nonneg_left hraise
      (Real.rpow_nonneg hB4_pos.le (-(2 * (2 - p) / p)))
    refine hmul.trans_eq ?_
    calc
      khintchineUpperConst 4 ^ (-(2 * (2 - p) / p)) *
          ((rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) *
            khintchineUpperConst 4 ^ (2 * (2 - p) / p))
          = (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) *
              (khintchineUpperConst 4 ^ (-(2 * (2 - p) / p)) *
                khintchineUpperConst 4 ^ (2 * (2 - p) / p)) := by ring
      _ = (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) := by
            rw [← Real.rpow_add hB4_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- **Two-sided Rademacher–Khintchine inequality** (`Theorem 0.2 (3)`): for every `0 < p < ∞`,
there exist explicit positive constants `0 < A_p ≤ B_p` independent of `N` such that for all
`a : Fin N → ℂ`,
`A_p (∑ |a_k|²)^{1/2} ≤ (𝔼[|∑ ε_k a_k|^p])^{1/p} ≤ B_p (∑ |a_k|²)^{1/2}`. -/
theorem khintchine_inequality {p : ℝ} (hp : 0 < p) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ (N : ℕ) (a : Fin N → ℂ),
      A * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) ∧
      (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) ≤
        B * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2) :=
  ⟨khintchineLowerConst p, khintchineUpperConst p,
    khintchineLowerConst_pos hp, khintchineLowerConst_le_upper hp,
    fun _ a => ⟨khintchine_lower hp a, khintchine_upper hp a⟩⟩

/-! ### Combined Theorem 0.2 (`thm_young_minkowski_khintchine`) -/

/-- **Theorem 0.2 (Young, Minkowski, and Khintchine Inequalities)**:
1. Young's convolution inequality on `𝕋ⁿ = UnitAddTorus (Fin n)` for `1 ≤ p, q, r ≤ ∞` with
   `p⁻¹ + q⁻¹ = 1 + r⁻¹` (plus the general σ-finite abelian group version on `(G, μ_G)`).
2. Minkowski's integral inequality for `1 ≤ p ≤ ∞` on σ-finite measure spaces `(X, μ)` and `(Y, ν)`.
3. Two-sided Rademacher–Khintchine inequality for all `0 < p < ∞` with dimension-free constants
   `0 < A_p ≤ B_p`. -/
theorem thm_young_minkowski_khintchine
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    (∀ (n : ℕ) {p q r : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → 1 ≤ r → p⁻¹ + q⁻¹ = 1 + r⁻¹ →
      ∀ (K f : UnitAddTorus (Fin n) → ℂ),
        eLpNorm (torusConv K f) r (torusMeasure n) ≤
          eLpNorm K p (torusMeasure n) * eLpNorm f q (torusMeasure n)) ∧
    (∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {F : X × Y → ℂ}, AEStronglyMeasurable F (μ.prod ν) →
      eLpNorm (fun x => ∫ y, F (x, y) ∂ν) p μ ≤
        ∫⁻ y, eLpNorm (fun x => F (x, y)) p μ ∂ν) ∧
    (∀ {p : ℝ}, 0 < p →
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ (N : ℕ) (a : Fin N → ℂ),
        A * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) ∧
        (rademacherAvg (fun ε => ‖rademacherSum a ε‖ ^ p)) ^ (1 / p) ≤
          B * (∑ k : Fin N, ‖a k‖ ^ 2) ^ ((1 : ℝ) / 2)) ∧
    (∀ {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
      (μ_G : Measure G) [SigmaFinite μ_G] [μ_G.IsAddLeftInvariant] [μ_G.IsNegInvariant]
      {p q r : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → 1 ≤ r → p⁻¹ + q⁻¹ = 1 + r⁻¹ →
      ∀ (K f : G → ℂ),
        eLpNorm (groupConv μ_G K f) r μ_G ≤ eLpNorm K p μ_G * eLpNorm f q μ_G) :=
  ⟨fun _ {_ _ _} hp hq hr hpqr K f => torusYoung_eLpNorm hp hq hr hpqr K f,
   fun {_} hp {_} hF => minkowski_integral_le hp hF,
   fun {_} hp => khintchine_inequality hp,
   by intro G _ _ _ _ μ_G _ _ _ p q r hp hq hr hpqr K f
      exact groupConv_eLpNorm_le μ_G hp hq hr hpqr K f⟩

end BotgeAnalysis3Lean.Core
