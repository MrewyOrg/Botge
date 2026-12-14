/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3CertBounds
public import BotgeAnalysisLean.SU3ContinuumTorus

/-!
# Minimal Spectral Mass-Gap Dominance for 2D `SU(3)`

Proves that the fundamental representation `(1, 0)` (and its conjugate `(0, 1)`) strictly maximizes
the character transfer ratio `u_{p,q}(β)` and strictly minimizes the string tension `σ_{p,q}(β)`
among all nontrivial irreps `(p, q) ∉ {(0, 0), (1, 0), (0, 1)}`:

1. Exact Casimir strict minimum `irrepCasimir 1 0 = 4 / 3 < irrepCasimir p q`.
2. Parseval and complement-remainder cutoffs bounding `u_{p,q}(β)` by `√R_F / d_min`.
3. Universal strong-coupling dominance on `(0, 1 / 50]` and weak-coupling dominance on `[β₀, ∞)`.
4. Kernel-certified universal dominance across all 9 couplings in `su3AllowedCouplings` reusing
   `SU3CertData` witnesses `w.cs1`, `w.z2W`, and `su3Witnesses_check` (zero new Bessel checks).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Filter

/-! ### Exact Casimir Minimum and Character-Ratio Helpers -/

theorem irrepDim_ge_six_of_sum_ge_two {p q : ℕ} (h : 2 ≤ p + q) : 6 ≤ irrepDim p q := by
  have hmul := two_mul_irrepDim p q
  have h12 : 12 ≤ (p + 1) * (q + 1) * (p + q + 2) := by
    by_cases hp : p = 0
    · subst hp
      have hq : 2 ≤ q := by omega
      nlinarith
    · by_cases hq : q = 0
      · subst hq
        have hp2 : 2 ≤ p := by omega
        nlinarith
      · have hp1 : 2 ≤ p + 1 := by omega
        have hq1 : 2 ≤ q + 1 := by omega
        have hpq2 : 4 ≤ p + q + 2 := by omega
        have h4 : 4 ≤ (p + 1) * (q + 1) := by nlinarith
        nlinarith
  omega

theorem three_le_irrepCasimir_of_sum_ge_two {p q : ℕ} (h : 2 ≤ p + q) : 3 ≤ irrepCasimir p q := by
  unfold irrepCasimir
  have h9 : 9 ≤ p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q := by
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> nlinarith
  have hcast : (9 : ℝ) ≤ ((p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q : ℕ) : ℝ) := by
    exact_mod_cast h9
  linarith

theorem irrepCasimir_one_zero_strict_min {p q : ℕ}
    (h00 : ¬(p = 0 ∧ q = 0)) (h10 : ¬(p = 1 ∧ q = 0)) (h01 : ¬(p = 0 ∧ q = 1)) :
    irrepCasimir 1 0 < irrepCasimir p q := by
  have h2 : 2 ≤ p + q := by omega
  have h3 := three_le_irrepCasimir_of_sum_ge_two h2
  rw [irrepCasimir_one_zero]
  linarith

theorem su3StringTension_lt_of_ratio_lt {p q : ℕ} {β : ℝ} (hβ : 0 < β)
    (h : su3CharRatio p q β < su3CharRatio 1 0 β) :
    su3StringTension 1 0 β < su3StringTension p q β := by
  unfold su3StringTension
  have hu_pos : 0 < su3CharRatio p q β := su3CharRatio_pos hβ
  have hlog : Real.log (su3CharRatio p q β) < Real.log (su3CharRatio 1 0 β) :=
    Real.log_lt_log hu_pos h
  linarith

/-! ### Parseval and Complement-Remainder Spectral Cutoffs -/

theorem su3CharRatio_le_sqrt_parseval {p q : ℕ} {β : ℝ} (hβ : 0 < β) :
    su3CharRatio p q β ≤ Real.sqrt (su3PlaqZ (2 * β)) / ((irrepDim p q : ℝ) * su3PlaqZ β) := by
  have hb := su3_bessel_inequality ({(p, q)} : Finset (ℕ × ℕ)) β
  rw [Finset.sum_singleton] at hb
  have hc_nn : 0 ≤ su3CharCoeff p q β := (su3CharCoeff_pos hβ).le
  have hsqrt : su3CharCoeff p q β ≤ Real.sqrt (su3PlaqZ (2 * β)) := by
    rw [← Real.sqrt_sq hc_nn]
    exact Real.sqrt_le_sqrt hb
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) * su3PlaqZ β := by
    have hd : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
    exact mul_pos hd (su3PlaqZ_pos β)
  unfold su3CharRatio
  exact div_le_div_of_nonneg_right hsqrt hd_pos.le

theorem su3CharRatio_lt_one_zero_of_dim_gt {p q : ℕ} {β : ℝ} (hβ : 0 < β)
    (hd : Real.sqrt (su3PlaqZ (2 * β)) / (su3PlaqZ β * su3CharRatio 1 0 β) <
      (irrepDim p q : ℝ)) :
    su3CharRatio p q β < su3CharRatio 1 0 β := by
  have hz : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hu10 : 0 < su3CharRatio 1 0 β := su3CharRatio_pos hβ
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hmul : Real.sqrt (su3PlaqZ (2 * β)) / ((irrepDim p q : ℝ) * su3PlaqZ β) <
      su3CharRatio 1 0 β := by
    have h1 : Real.sqrt (su3PlaqZ (2 * β)) <
        (irrepDim p q : ℝ) * (su3PlaqZ β * su3CharRatio 1 0 β) :=
      (div_lt_iff₀ (mul_pos hz hu10)).mp hd
    rw [div_lt_iff₀ (mul_pos hd_pos hz)]
    linarith
  exact (su3CharRatio_le_sqrt_parseval hβ).trans_lt hmul

theorem su3CharRatio_sq_le_complement_div_dim_sq {F : Finset (ℕ × ℕ)} {p q : ℕ}
    (hmem : (p, q) ∉ F) (β : ℝ) :
    su3CharRatio p q β ^ 2 ≤
      (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 - ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) /
        (irrepDim p q : ℝ) ^ 2 := by
  have hcomp := su3_bessel_inequality (insert (p, q) F) β
  rw [Finset.sum_insert hmem] at hcomp
  have hz2 : 0 < su3PlaqZ β ^ 2 := sq_pos_of_pos (su3PlaqZ_pos β)
  have hdiv : su3CharCoeff p q β ^ 2 / su3PlaqZ β ^ 2 +
      ∑ r ∈ F, su3CharCoeff r.1 r.2 β ^ 2 / su3PlaqZ β ^ 2 ≤
      su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 := by
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hcomp hz2.le
  have hc_le : (su3CharCoeff p q β / su3PlaqZ β) ^ 2 ≤
      su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 - ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 := by
    simp_rw [div_pow] at hdiv ⊢
    linarith
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hd2 : (0 : ℝ) < (irrepDim p q : ℝ) ^ 2 := sq_pos_of_pos hd_pos
  have hrat : (irrepDim p q : ℝ) ^ 2 * su3CharRatio p q β ^ 2 =
      (su3CharCoeff p q β / su3PlaqZ β) ^ 2 := by
    unfold su3CharRatio
    have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
    rw [div_pow, div_pow, mul_pow]
    field_simp [hd_pos.ne', hz_ne]
  rw [le_div_iff₀' hd2, hrat]
  exact hc_le

theorem su3CharRatio_le_sqrt_complement_div_dMin {F : Finset (ℕ × ℕ)} {p q dMin : ℕ}
    (hmem : (p, q) ∉ F) (hd0 : 0 < dMin) (hd : dMin ≤ irrepDim p q) {β : ℝ} (hβ : 0 < β) :
    su3CharRatio p q β ≤
      Real.sqrt
        (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 - ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) /
        (dMin : ℝ) := by
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast hd0
  have hd_le : (dMin : ℝ) ≤ (irrepDim p q : ℝ) := by exact_mod_cast hd
  have hd2_le : (dMin : ℝ) ^ 2 ≤ (irrepDim p q : ℝ) ^ 2 := by nlinarith
  have hsq := su3CharRatio_sq_le_complement_div_dim_sq hmem β
  have hRF_nn : 0 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 :=
    (su3_bessel_complement_bound F β).1
  have hsq_d : su3CharRatio p q β ^ 2 ≤
      (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) / (dMin : ℝ) ^ 2 :=
    hsq.trans (div_le_div_of_nonneg_left hRF_nn (sq_pos_of_pos hdMin_pos) hd2_le)
  have hu_nn : 0 ≤ su3CharRatio p q β := (su3CharRatio_pos hβ).le
  calc
    su3CharRatio p q β = Real.sqrt (su3CharRatio p q β ^ 2) := (Real.sqrt_sq hu_nn).symm
    _ ≤ Real.sqrt ((su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
          ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) / (dMin : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hsq_d
    _ = Real.sqrt (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
          ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) / (dMin : ℝ) := by
        rw [Real.sqrt_div hRF_nn, Real.sqrt_sq hdMin_pos.le]

theorem su3CharRatio_lt_one_zero_of_complement {F : Finset (ℕ × ℕ)} {p q dMin : ℕ}
    (hmem : (p, q) ∉ F) (hd0 : 0 < dMin) (hd : dMin ≤ irrepDim p q) {β : ℝ} (hβ : 0 < β)
    (hrem : su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 <
      (dMin : ℝ) ^ 2 * su3CharRatio 1 0 β ^ 2) :
    su3CharRatio p q β < su3CharRatio 1 0 β := by
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast hd0
  have hu10_pos : 0 < su3CharRatio 1 0 β := su3CharRatio_pos hβ
  have hbd := su3CharRatio_le_sqrt_complement_div_dMin hmem hd0 hd hβ
  have hsqrt : Real.sqrt (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) <
      (dMin : ℝ) * su3CharRatio 1 0 β := by
    have hr := Real.sqrt_lt_sqrt (su3_bessel_complement_bound F β).1 hrem
    rwa [← mul_pow, Real.sqrt_sq (mul_pos hdMin_pos hu10_pos).le] at hr
  have hdiv : Real.sqrt (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) / (dMin : ℝ) <
      su3CharRatio 1 0 β :=
    (div_lt_iff₀' hdMin_pos).mpr hsqrt
  exact hbd.trans_lt hdiv

/-! ### Strong-Coupling Universal Minimal-Gap Dominance -/

private theorem pieri_series_summable (p q : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable fun n : ℕ =>
      ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n) := by
  have hdom : Summable fun n : ℕ => β ^ n / (n.factorial : ℝ) := Real.summable_pow_div_factorial β
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hp : (pieriCoeff n p q : ℝ) ≤ (6 : ℝ) ^ n := by exact_mod_cast pieriCoeff_le_six_pow n p q
  have hmul : ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n p q : ℝ) / (2 : ℝ) ^ n) ≤
      ((β / 3) ^ n / (n.factorial : ℝ)) * ((6 : ℝ) ^ n / (2 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by positivity)) (by positivity)
  have heq : ((β / 3) ^ n / (n.factorial : ℝ)) * ((6 : ℝ) ^ n / (2 : ℝ) ^ n) =
      β ^ n / (n.factorial : ℝ) := by
    rw [← div_pow, show (6 : ℝ) / 2 = 3 by norm_num, div_mul_eq_mul_div, ← mul_pow,
      div_mul_cancel₀ _ (by norm_num)]
  exact hmul.trans_eq heq

theorem one_le_su3PlaqZ {β : ℝ} (hβ : 0 ≤ β) : 1 ≤ su3PlaqZ β := by
  have hts : su3PlaqZ β =
      ∑' n : ℕ, ((β / 3) ^ n / (n.factorial : ℝ)) * ((pieriCoeff n 0 0 : ℝ) / (2 : ℝ) ^ n) :=
    su3CharCoeff_eq_tsum_pieri 0 0 β
  rw [hts]
  have hs := pieri_series_summable 0 0 hβ
  have h0 : (1 : ℝ) ≤
      ((β / 3) ^ 0 / ((0 : ℕ).factorial : ℝ)) * ((pieriCoeff 0 0 0 : ℝ) / (2 : ℝ) ^ 0) := by
    have hp := pieriCoeff_pos_at 0 0
    have hpR : (1 : ℝ) ≤ (pieriCoeff 0 0 0 : ℝ) := by exact_mod_cast hp
    simpa using hpR
  exact h0.trans (hs.le_tsum 0 fun k _ => by positivity)

theorem su3CharRatio_le_sq_div_four {p q : ℕ} (h2 : 2 ≤ p + q) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : su3CharRatio p q β ≤ β ^ 2 / 4 := by
  have hts := su3CharCoeff_eq_tsum_pieri p q β
  have hs := pieri_series_summable p q hβ0.le
  have h0 : ((β / 3) ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ((pieriCoeff 0 p q : ℝ) / (2 : ℝ) ^ 0) = 0 := by
    rw [pieriCoeff_support 0 p q (by omega)]; simp
  have h1 : ((β / 3) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
      ((pieriCoeff 1 p q : ℝ) / (2 : ℝ) ^ 1) = 0 := by
    rw [pieriCoeff_support 1 p q (by omega)]; simp
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, zero_add, zero_add] at hsplit
  have hshift :
      su3CharCoeff p q β =
        ∑' k : ℕ, ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          ((pieriCoeff (k + 2) p q : ℝ) / (2 : ℝ) ^ (k + 2)) := by
    rw [hts, ← hsplit]
  have hterm : ∀ k : ℕ,
      ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        ((pieriCoeff (k + 2) p q : ℝ) / (2 : ℝ) ^ (k + 2)) ≤
      (β ^ 2 / 2) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hp : (pieriCoeff (k + 2) p q : ℝ) ≤ (6 : ℝ) ^ (k + 2) := by
      exact_mod_cast pieriCoeff_le_six_pow (k + 2) p q
    have hfac : 2 * k.factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      have hk1 : 2 ≤ (k + 1 + 1) * (k + 1) := by nlinarith
      nlinarith [Nat.factorial_pos k]
    have hfacR : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast hfac
    have hpow_le : β ^ (k + 2) ≤ β ^ 2 := by
      rw [pow_add, mul_comm (β ^ k) (β ^ 2)]
      exact mul_le_of_le_one_right (sq_nonneg β) (pow_le_one₀ hβ0.le hβ1)
    have hstep1 :
        ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          ((pieriCoeff (k + 2) p q : ℝ) / (2 : ℝ) ^ (k + 2)) ≤
        ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) * ((6 : ℝ) ^ (k + 2) / (2 : ℝ) ^ (k + 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by positivity)) (by positivity)
    have hstep2 :
        ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) * ((6 : ℝ) ^ (k + 2) / (2 : ℝ) ^ (k + 2)) =
        β ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      rw [← div_pow, show (6 : ℝ) / 2 = 3 by norm_num, div_mul_eq_mul_div, ← mul_pow,
        div_mul_cancel₀ _ (by norm_num)]
    have hstep3 : β ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ β ^ 2 / (2 * (k.factorial : ℝ)) :=
      div_le_div₀ (sq_nonneg β) hpow_le (by positivity) hfacR
    have hstep4 : β ^ 2 / (2 * (k.factorial : ℝ)) =
        (β ^ 2 / 2) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [one_pow]; ring
    exact hstep1.trans (hstep2.trans_le (hstep3.trans_eq hstep4))
  have hdom : Summable fun k : ℕ => (β ^ 2 / 2) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial 1).mul_left (β ^ 2 / 2)
  have hs_shift : Summable fun k : ℕ =>
      ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        ((pieriCoeff (k + 2) p q : ℝ) / (2 : ℝ) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hs
  have hc_le : su3CharCoeff p q β ≤ (3 / 2 : ℝ) * β ^ 2 := by
    rw [hshift]
    calc
      ∑' k : ℕ, ((β / 3) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          ((pieriCoeff (k + 2) p q : ℝ) / (2 : ℝ) ^ (k + 2))
          ≤ ∑' k : ℕ, (β ^ 2 / 2) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) :=
            hs_shift.tsum_le_tsum hterm hdom
      _ = (β ^ 2 / 2) * Real.exp 1 := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
            congr 1
            simpa [div_eq_mul_inv] using
              (congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) 1).symm
      _ ≤ (β ^ 2 / 2) * 3 := by
            have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 / 2 : ℝ) * β ^ 2 := by ring
  have hd6 : (6 : ℝ) ≤ (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_ge_six_of_sum_ge_two h2
  have hz1 : (1 : ℝ) ≤ su3PlaqZ β := one_le_su3PlaqZ hβ0.le
  have hden : (6 : ℝ) ≤ (irrepDim p q : ℝ) * su3PlaqZ β := by nlinarith
  unfold su3CharRatio
  calc
    su3CharCoeff p q β / ((irrepDim p q : ℝ) * su3PlaqZ β)
        ≤ ((3 / 2 : ℝ) * β ^ 2) / 6 := div_le_div₀ (by positivity) hc_le (by norm_num) hden
    _ = β ^ 2 / 4 := by ring

theorem su3_mass_gap_dominance_strong {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 50)
    {p q : ℕ} (h00 : ¬(p = 0 ∧ q = 0)) (h10 : ¬(p = 1 ∧ q = 0)) (h01 : ¬(p = 0 ∧ q = 1)) :
    su3CharRatio p q β < su3CharRatio 1 0 β ∧
      su3StringTension 1 0 β < su3StringTension p q β := by
  have h2 : 2 ≤ p + q := by omega
  have hupq := su3CharRatio_le_sq_div_four h2 hβ0 (hβ1.trans (by norm_num))
  have hbd := su3CharRatio_one_zero_strong_bound hβ0.le (hβ1.trans (by norm_num))
  have hlow := (abs_le.mp hbd).1
  have hlt : su3CharRatio p q β < su3CharRatio 1 0 β := by nlinarith
  exact ⟨hlt, su3StringTension_lt_of_ratio_lt hβ0 hlt⟩

/-! ### Weak-Coupling Universal Minimal-Gap Dominance -/

private theorem su3_weak_tail_lt_fund {β₀ c₁ MZ : ℝ} (_hβ₀ : 1 ≤ β₀) (hc₁ : 0 < c₁) (hMZ : 0 < MZ)
    (hc1 : ∀ (p q : ℕ) {β : ℝ}, β₀ ≤ β → (p + q : ℝ) ≤ 32 * Real.sqrt β →
      su3CharRatio p q β ≤ Real.exp (-c₁ * irrepCasimir p q / β))
    (hc2 : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧ ∀ (p q : ℕ) {β : ℝ}, β₀ ≤ β →
      32 * Real.sqrt β < (p + q : ℝ) → su3CharRatio p q β ≤ 1 - c₂) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ {β : ℝ}, β₁ ≤ β →
      ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
        su3CharRatio p q β < su3CharRatio 1 0 β := by
  let _ := hMZ
  rcases hc2 with ⟨c₂, hc₂_pos, _, hreg2⟩
  have hlim10 : Filter.Tendsto (fun β : ℝ => β * (1 - su3CharRatio 1 0 β))
      Filter.atTop (nhds 4) := by
    have h := tendsto_beta_mul_one_sub_su3CharRatio 1 0
    rw [irrepCasimir_one_zero] at h
    norm_num at h
    exact h
  have hev_fund : ∀ᶠ β : ℝ in Filter.atTop, β * (1 - su3CharRatio 1 0 β) < 5 :=
    hlim10.eventually (Iio_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev_fund with ⟨β_f, hβ_f⟩
  let M : ℕ := Nat.ceil (6 / c₁) + 1
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
      (fun r => 2 ≤ r.1 + r.2 ∧ r.1 + r.2 ≤ M)
  have hev_fin : ∀ r ∈ S, ∀ᶠ β : ℝ in Filter.atTop,
      su3CharRatio r.1 r.2 β < su3CharRatio 1 0 β := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have h2 : 2 ≤ r.1 + r.2 := hr'.2.1
    have h3 := three_le_irrepCasimir_of_sum_ge_two h2
    have hlim_r := tendsto_beta_mul_one_sub_su3CharRatio r.1 r.2
    have hdiff : Filter.Tendsto
        (fun β : ℝ => β * (1 - su3CharRatio r.1 r.2 β) - β * (1 - su3CharRatio 1 0 β))
        Filter.atTop (nhds (3 * irrepCasimir r.1 r.2 - 4)) :=
      hlim_r.sub hlim10
    have hpos : ∀ᶠ β : ℝ in Filter.atTop,
        0 < β * (1 - su3CharRatio r.1 r.2 β) - β * (1 - su3CharRatio 1 0 β) :=
      hdiff.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hpos, Filter.eventually_gt_atTop (0 : ℝ)] with β hgt hβ_pos
    have hmul : β * su3CharRatio r.1 r.2 β < β * su3CharRatio 1 0 β := by linarith
    exact lt_of_mul_lt_mul_left hmul hβ_pos.le
  have hev_all : ∀ᶠ β : ℝ in Filter.atTop, ∀ r ∈ S,
      su3CharRatio r.1 r.2 β < su3CharRatio 1 0 β :=
    (Finset.eventually_all S).mpr hev_fin
  rcases Filter.eventually_atTop.mp hev_all with ⟨β_S, hβ_S⟩
  let β_cut : ℝ := max (max β₀ (max β_f β_S)) (max 31 (5 / c₂ + 1))
  have hβ_cut_pos : 0 < β_cut := by
    have : (31 : ℝ) ≤ β_cut := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  refine ⟨β_cut, hβ_cut_pos, fun {β} hβ p q h00 h10 h01 => ?_⟩
  have hβ_ge0 : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_gef : β_f ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ_geS : β_S ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβ)
  have hβ_31 : 31 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ_c2 : 5 / c₂ + 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hβ_pos : 0 < β := by linarith
  have h10_lb : 1 - 5 / β < su3CharRatio 1 0 β := by
    have hlt := hβ_f β hβ_gef
    have hdiv : 1 - su3CharRatio 1 0 β < 5 / β := (lt_div_iff₀' hβ_pos).mpr hlt
    linarith
  have h2 : 2 ≤ p + q := by omega
  by_cases hpqM : p + q ≤ M
  · have hmem : (p, q) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        h2, hpqM⟩
    exact hβ_S β hβ_geS (p, q) hmem
  · have hM_lt : M < p + q := by omega
    by_cases hreg : (p + q : ℝ) ≤ 32 * Real.sqrt β
    · have hc_ge : 6 ≤ c₁ * irrepCasimir p q := by
        have hM_le : 6 / c₁ ≤ (p + q : ℝ) := by
          have h1 : 6 / c₁ ≤ (Nat.ceil (6 / c₁) : ℝ) := Nat.le_ceil _
          have h2' : (Nat.ceil (6 / c₁) : ℝ) < (p + q : ℝ) := by
            have : Nat.ceil (6 / c₁) < p + q := by omega
            exact_mod_cast this
          linarith
        have hsum : (p : ℝ) + (q : ℝ) ≤ irrepCasimir p q := irrepCasimir_ge_nat_sum p q
        have h6 : 6 / c₁ ≤ irrepCasimir p q := hM_le.trans hsum
        exact (div_le_iff₀' hc₁).mp h6
      have hexp_le : Real.exp (-c₁ * irrepCasimir p q / β) ≤ Real.exp (-6 / β) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hβ_pos.le)
      have hexp_inv : Real.exp (-6 / β) ≤ (1 + 6 / β)⁻¹ := by
        have hneg : -6 / β = -(6 / β) := by ring
        rw [hneg, Real.exp_neg]
        have hadd : 1 + 6 / β ≤ Real.exp (6 / β) := by linarith [Real.add_one_le_exp (6 / β)]
        exact inv_anti₀ (by positivity) hadd
      have hinv_lt : (1 + 6 / β)⁻¹ < 1 - 5 / β := by
        have hpos6 : 0 < β + 6 := by linarith
        have heq : (1 + 6 / β)⁻¹ = 1 - 6 / (β + 6) := by
          field_simp [hβ_pos.ne', hpos6.ne']
          ring
        rw [heq]
        have hcmp : 5 / β < 6 / (β + 6) := by
          rw [div_lt_div_iff₀ hβ_pos hpos6]
          linarith
        linarith
      exact (hc1 p q hβ_ge0 hreg).trans_lt
        (hexp_le.trans_lt (hexp_inv.trans_lt (hinv_lt.trans h10_lb)))
    · have hgt : 32 * Real.sqrt β < (p + q : ℝ) := lt_of_not_ge hreg
      have h2_le := hreg2 p q hβ_ge0 hgt
      have hc2_gt : 5 / β < c₂ := by
        rw [div_lt_iff₀ hβ_pos]
        have : 5 / c₂ < β := by linarith
        exact (div_lt_iff₀' hc₂_pos).mp this
      linarith

theorem su3_mass_gap_dominance_weak :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {β : ℝ}, β₀ ≤ β →
      ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
        su3CharRatio p q β < su3CharRatio 1 0 β ∧
          su3StringTension 1 0 β < su3StringTension p q β := by
  obtain ⟨β_p, _, MZ, hβ_p, _, hMZ, hZ⟩ := plaqz_rescaled_bounds
  have hZ_ub : ∀ {β : ℝ}, β_p ≤ β → β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ :=
    fun h => (hZ h).2
  obtain ⟨c₁, hc₁, hc1⟩ := regime1_exponential_bound hβ_p hMZ hZ_ub
  have hc2 := regime2_oscillation_gap hβ_p hMZ hZ_ub
  obtain ⟨β₀, hβ₀_pos, hdom⟩ := su3_weak_tail_lt_fund hβ_p hc₁ hMZ hc1 hc2
  refine ⟨β₀, hβ₀_pos, fun {β} hβ p q h00 h10 h01 => ?_⟩
  have hlt := hdom hβ p q h00 h10 h01
  exact ⟨hlt, su3StringTension_lt_of_ratio_lt (lt_of_lt_of_le hβ₀_pos hβ) hlt⟩

/-! ### Kernel-Certified Universal Minimal-Gap Dominance (`su3AllowedCouplings`) -/

private theorem fiv_lt_of_hi_lt_lo {a b : Fiv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y)
    (hlt : a.hi < b.lo) : x < y := by
  have h1 : (a.hi : ℝ) / scaleR < (b.lo : ℝ) / scaleR :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) scaleR_pos
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le h1 hb.1)

/-- Accumulate `∑_{p + q ≤ P} (c_{p,q} / z₁)²` from symmetric witness table `cs`. -/
def gapTriSum (cs : List (ℕ × ℕ × Fiv)) (z1 : Fiv) (P : ℕ) : Fiv :=
  (List.range (P + 1)).foldl (fun acc p =>
    (List.range (P + 1 - p)).foldl (fun acc' q =>
      let c := (lookupCoeff (min p q) (max p q) cs).getD Fiv.zero
      acc'.add (c.div z1).sq) acc) Fiv.zero

private theorem foldl_range_add_one {f : ℕ → Fiv} {fg : ℕ → ℝ} (n : ℕ)
    (hf : ∀ i < n, (f i).contains (fg i)) (a0 : Fiv) (r0 : ℝ) (ha0 : a0.contains r0) :
    ((List.range n).foldl (fun acc i => acc.add (f i)) a0).contains
      (r0 + ∑ i ∈ Finset.range n, fg i) := by
  induction n generalizing a0 r0 with
  | zero => simpa using ha0
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (fun i hi => hf i (by omega)) a0 r0 ha0
    have h1 := Fiv.add_sound hprev (hf n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, ← add_assoc]
    exact h1

private theorem gapTriSum_sound {cs : List (ℕ × ℕ × Fiv)} (z1 : Fiv) {β : ℝ}
    (hz1 : z1.contains (su3PlaqZ β)) (hz1_pos : 0 < z1.lo) (P : ℕ)
    (hcs : ∀ p q : ℕ, p + q ≤ P → p ≤ q →
      ((lookupCoeff p q cs).getD Fiv.zero).contains (su3CharCoeff p q β)) :
    let F := (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter (fun r => r.1 + r.2 ≤ P)
    (gapTriSum cs z1 P).contains
      (∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) := by
  intro F
  have hsymm : ∀ p q : ℕ, p + q ≤ P →
      ((lookupCoeff (min p q) (max p q) cs).getD Fiv.zero).contains (su3CharCoeff p q β) := by
    intro p q hpq
    by_cases hp : p ≤ q
    · simpa [min_eq_left hp, max_eq_right hp] using hcs p q hpq hp
    · have hq : q ≤ p := by omega
      rw [su3CharCoeff_conj p q β]
      simpa [min_eq_right hq, max_eq_left hq] using hcs q p (by omega) hq
  have houter : ∀ n : ℕ, n ≤ P + 1 → ∀ acc : Fiv, ∀ r0 : ℝ, acc.contains r0 →
      let out := (List.range n).foldl (fun acc p =>
        (List.range (P + 1 - p)).foldl (fun acc' q =>
          let c := (lookupCoeff (min p q) (max p q) cs).getD Fiv.zero
          acc'.add (c.div z1).sq) acc) acc
      out.contains (r0 + ∑ p ∈ Finset.range n,
        ∑ q ∈ Finset.range (P + 1 - p), (su3CharCoeff p q β / su3PlaqZ β) ^ 2) := by
    intro n hn
    induction n with
    | zero => intro acc r0 hacc; simpa using hacc
    | succ n ih =>
      intro acc r0 hacc
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega) acc r0 hacc
      have hinner := foldl_range_add_one (P + 1 - n)
        (f := fun q => (((lookupCoeff (min n q) (max n q) cs).getD Fiv.zero).div z1).sq)
        (fg := fun q => (su3CharCoeff n q β / su3PlaqZ β) ^ 2)
        (fun q hq => Fiv.sq_sound (Fiv.div_sound (hsymm n q (by omega)) hz1 hz1_pos))
        _ _ hprev
      rw [Finset.sum_range_succ, ← add_assoc]
      exact hinner
  have hmain := houter (P + 1) le_rfl Fiv.zero 0 Fiv.zero_contains
  have hsum_F :
      (∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) =
        ∑ p ∈ Finset.range (P + 1), ∑ q ∈ Finset.range (P + 1 - p),
          (su3CharCoeff p q β / su3PlaqZ β) ^ 2 := by
    dsimp [F]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    rw [← Finset.sum_filter]
    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simpa [gapTriSum, hsum_F] using hmain

/-- Kernel-checkable predicate verifying `u_{p,q}(β) < u_{1,0}(β)` for all `(p, q)` outside
`{(0, 0), (1, 0), (0, 1)}` using witness triangle `max 1 w.pMax` and Parseval complement. -/
def su3GapCheck (w : SU3RowWitness) : Bool :=
  let P := max 1 w.pMax
  let z1Iv := (lookupCoeff 0 0 w.cs1).getD Fiv.zero
  let c10Iv := (lookupCoeff 0 1 w.cs1).getD Fiv.zero
  let denom10 := (Fiv.ofNat 3).mul z1Iv
  let u10Iv := c10Iv.div denom10
  let z1Sq := z1Iv.sq
  let sumSq := gapTriSum w.cs1 z1Iv P
  let remIv := ((w.z2W.div z1Sq).sub sumSq).clampNonneg
  let dMin := (P + 2) * (P + 3) / 2
  let rhsTail := (Fiv.ofNat (dMin ^ 2)).mul u10Iv.sq
  decide (0 < z1Iv.lo) &&
  decide (0 < denom10.lo) &&
  decide (0 < u10Iv.lo) &&
  decide (0 < z1Sq.lo) &&
  decide (remIv.hi < rhsTail.lo) &&
  (List.range (P + 1)).all fun p =>
    (List.range (P + 1 - p)).all fun q =>
      if p ≤ q && !(p == 0 && q == 0) && !(p == 0 && q == 1) then
        let cIv := (lookupCoeff p q w.cs1).getD Fiv.zero
        let denomPQ := (Fiv.ofNat (irrepDim p q)).mul z1Iv
        let uPQIv := cIv.div denomPQ
        decide (0 < denomPQ.lo) && decide (uPQIv.hi < u10Iv.lo)
      else true

theorem su3GapCheck_sound (w : SU3RowWitness) (hw : su3WitnessCheck w = true)
    (hgap : su3GapCheck w = true) :
    let β : ℝ := (w.row.betaNum : ℝ) / (w.row.betaDen : ℝ)
    ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
      su3CharRatio p q β < su3CharRatio 1 0 β := by
  intro β p q h00 h10 h01
  have henc := su3WitnessCheck_enclosures w hw
  rcases henc with ⟨hbN, hbD, hz1, hz1lo, hc10, _, hz2, htri_s⟩
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hbN) (Nat.cast_pos.mpr hbD)
  unfold su3GapCheck at hgap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgap
  rcases hgap with ⟨⟨⟨⟨⟨_, hden10⟩, _⟩, hz1sq⟩, hrem_lt⟩, hall⟩
  set P := max 1 w.pMax
  set z1Iv := (lookupCoeff 0 0 w.cs1).getD Fiv.zero
  set c10Iv := (lookupCoeff 0 1 w.cs1).getD Fiv.zero
  set u10Iv := c10Iv.div ((Fiv.ofNat 3).mul z1Iv)
  set F := (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter (fun r => r.1 + r.2 ≤ P)
  have hu10_iv : u10Iv.contains (su3CharRatio 1 0 β) := by
    have hden := Fiv.mul_sound (Fiv.ofNat_sound 3) hz1
    have hdiv := Fiv.div_sound hc10 hden hden10
    simpa [u10Iv, su3CharRatio, irrepDim_one_zero] using hdiv
  have hsum_iv := gapTriSum_sound z1Iv hz1 hz1lo P htri_s
  have hrem_nn : 0 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2 :=
    (su3_bessel_complement_bound F β).1
  have hrem_iv : (((w.z2W.div z1Iv.sq).sub (gapTriSum w.cs1 z1Iv P)).clampNonneg).contains
      (su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
        ∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) :=
    Fiv.clampNonneg_sound
      (Fiv.sub_sound (Fiv.div_sound hz2 (Fiv.sq_sound hz1) hz1sq) hsum_iv) hrem_nn
  set dMin := (P + 2) * (P + 3) / 2
  have hdMin_pos : 0 < dMin := Nat.div_pos (by nlinarith) (by decide)
  have hrhs_iv : ((Fiv.ofNat (dMin ^ 2)).mul u10Iv.sq).contains
      ((dMin : ℝ) ^ 2 * su3CharRatio 1 0 β ^ 2) := by
    have h := Fiv.mul_sound (Fiv.ofNat_sound (dMin ^ 2)) (Fiv.sq_sound hu10_iv)
    push_cast at h ⊢
    exact h
  have htri_symm : ∀ a b : ℕ, a + b ≤ P →
      ¬(a = 0 ∧ b = 0) → ¬(a = 1 ∧ b = 0) → ¬(a = 0 ∧ b = 1) →
      su3CharRatio a b β < su3CharRatio 1 0 β := by
    intro a b hab h00' h10' h01'
    suffices hle : ∀ a' b' : ℕ, a' + b' ≤ P → a' ≤ b' →
        ¬(a' = 0 ∧ b' = 0) → ¬(a' = 0 ∧ b' = 1) → su3CharRatio a' b' β < su3CharRatio 1 0 β by
      by_cases hcmp : a ≤ b
      · exact hle a b hab hcmp h00' h01'
      · rw [su3CharRatio_conj a b β]
        exact hle b a (by omega) (by omega) (fun ⟨hb, ha⟩ => h00' ⟨ha, hb⟩)
          (fun ⟨hb, ha⟩ => h10' ⟨ha, hb⟩)
    intro a' b' hab' hle h00'' h01''
    have hrow := List.all_eq_true.mp hall a' (List.mem_range.mpr (by omega))
    have hcell := List.all_eq_true.mp hrow b' (List.mem_range.mpr (by omega))
    have hcond : (a' ≤ b' ∧ (!(a' == 0 && b' == 0)) = true) ∧
        (!(a' == 0 && b' == 1)) = true :=
      ⟨⟨hle, by simpa using not_and_or.mp h00''⟩, by simpa using not_and_or.mp h01''⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at hcell
    have hc_iv := htri_s a' b' hab' hle
    have hden_iv := Fiv.mul_sound (Fiv.ofNat_sound (irrepDim a' b')) hz1
    have hu_iv : (((lookupCoeff a' b' w.cs1).getD Fiv.zero).div
        ((Fiv.ofNat (irrepDim a' b')).mul z1Iv)).contains (su3CharRatio a' b' β) :=
      Fiv.div_sound hc_iv hden_iv hcell.1
    exact fiv_lt_of_hi_lt_lo hu_iv hu10_iv hcell.2
  by_cases hpq : p + q ≤ P
  · exact htri_symm p q hpq h00 h10 h01
  · have hnotF : (p, q) ∉ F := fun hmem =>
      hpq (Finset.mem_filter.mp hmem).2
    have hd : dMin ≤ irrepDim p q := irrepDim_ge_outside_triangle hpq
    have hrem_real := fiv_lt_of_hi_lt_lo hrem_iv hrhs_iv hrem_lt
    exact su3CharRatio_lt_one_zero_of_complement hnotF hdMin_pos hd hβ_pos hrem_real

private theorem su3GapCheck_0 : su3GapCheck su3Witness0 = true := by decide +kernel
private theorem su3GapCheck_1 : su3GapCheck su3Witness1 = true := by decide +kernel
private theorem su3GapCheck_2 : su3GapCheck su3Witness2 = true := by decide +kernel
private theorem su3GapCheck_3 : su3GapCheck su3Witness3 = true := by decide +kernel
private theorem su3GapCheck_4 : su3GapCheck su3Witness4 = true := by decide +kernel
private theorem su3GapCheck_5 : su3GapCheck su3Witness5 = true := by decide +kernel
private theorem su3GapCheck_6 : su3GapCheck su3Witness6 = true := by decide +kernel
private theorem su3GapCheck_7 : su3GapCheck su3Witness7 = true := by decide +kernel
private theorem su3GapCheck_8 : su3GapCheck su3Witness8 = true := by decide +kernel

theorem su3GapCheck_all : su3Witnesses.all su3GapCheck = true := by
  simp [su3Witnesses, su3GapCheck_0, su3GapCheck_1, su3GapCheck_2, su3GapCheck_3,
    su3GapCheck_4, su3GapCheck_5, su3GapCheck_6, su3GapCheck_7, su3GapCheck_8]

theorem su3_mass_gap_dominance_allowed :
    ∀ c ∈ su3AllowedCouplings,
      let β : ℝ := (c.1 : ℝ) / (c.2 : ℝ)
      ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
        su3CharRatio p q β < su3CharRatio 1 0 β ∧
          su3StringTension 1 0 β < su3StringTension p q β := by
  intro c hc β p q h00 h10 h01
  have hmap : su3Witnesses.map (fun w => (w.row.betaNum, w.row.betaDen)) = su3AllowedCouplings := by
    decide
  rw [← hmap, List.mem_map] at hc
  rcases hc with ⟨w, hw_mem, rfl⟩
  have hw := List.all_eq_true.mp su3Witnesses_check w hw_mem
  have hg := List.all_eq_true.mp su3GapCheck_all w hw_mem
  have henc := su3WitnessCheck_enclosures w hw
  have hβ_pos : 0 < (w.row.betaNum : ℝ) / (w.row.betaDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr henc.1) (Nat.cast_pos.mpr henc.2.1)
  have hlt := su3GapCheck_sound w hw hg p q h00 h10 h01
  exact ⟨hlt, su3StringTension_lt_of_ratio_lt hβ_pos hlt⟩

theorem su3_cylinder_mass_gap_minimal_allowed :
    ∀ c ∈ su3AllowedCouplings,
      let β : ℝ := (c.1 : ℝ) / (c.2 : ℝ)
      ∀ {L : ℕ}, 1 ≤ L →
        ∀ (p q : ℕ), ¬(p = 0 ∧ q = 0) → ¬(p = 1 ∧ q = 0) → ¬(p = 0 ∧ q = 1) →
          su3CylinderEig L p q β < su3CylinderEig L 1 0 β ∧
            su3MassGap L β < (L : ℝ) * su3StringTension p q β := by
  intro c hc β L hL p q h00 h10 h01
  have hdom := su3_mass_gap_dominance_allowed c hc p q h00 h10 h01
  have hmap : su3Witnesses.map (fun w => (w.row.betaNum, w.row.betaDen)) = su3AllowedCouplings := by
    decide
  rw [← hmap, List.mem_map] at hc
  rcases hc with ⟨w, hw_mem, rfl⟩
  have hw := List.all_eq_true.mp su3Witnesses_check w hw_mem
  have henc := su3WitnessCheck_enclosures w hw
  have hβ_pos : 0 < (w.row.betaNum : ℝ) / (w.row.betaDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr henc.1) (Nat.cast_pos.mpr henc.2.1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine ⟨?_, mul_lt_mul_of_pos_left hdom.2 hL_pos⟩
  unfold su3CylinderEig
  exact pow_lt_pow_left₀ hdom.1 (su3CharRatio_pos hβ_pos).le (by omega)

end

end BotgeAnalysisLean
