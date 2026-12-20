/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.FejerAnalysis
public import BotgeLean.Quadrant
public import BotgeLean.Rejection
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rejection-sampling stopping-time moments and sharper three-lobe acceptance floor

Extends `BotgeLean.Rejection` and `BotgeLean.Quadrant` with:

1. Probability-generating function `∑_{k ≥ 0} (1 - p)^k p z^{k+1} = p z / (1 - (1 - p) z)`
   for `|z| (1 - p) < 1` (`rejectionPgf_hasSum`).
2. Exact second moment `𝔼[τ²] = (2 - p) / p²` (`rejectionSecondMoment_hasSum`) and variance
   `Var(τ) = (1 - p) / p²` (`rejectionVariance_eq`).
3. Exponential tail bound `P(τ > K) = (1 - p)^K ≤ exp(-p K)` (`tailProb_le_exp`).
4. Sharper closed-form acceptance floor retaining the `d = 0` diagonal and both `d = ±1` lobes
   via `Quadrant.quadrant_split`:
   `P(Q) ≥ ½ q_s(0) + (½ - 1/N) (q_s(1) + q_s(-1))` (`quadrant_ge_three_lobes`,
   `rectangle_ge_three_lobes`), strictly exceeding `0.374` for all `N ≥ 4` and `1 ≤ L ≤ 6`
   (`quadrant_three_lobes_gt_374`).
-/

namespace BotgeLean

@[expose] public section

/-! ### Probability-generating function, variance, and exponential tail -/

/-- Exact PGF of the geometric draw count `τ`:
`∑_{k ≥ 0} (1 - p)^k p z^{k+1} = p z / (1 - (1 - p) z)` whenever `|z| (1 - p) < 1`. -/
theorem rejectionPgf_hasSum {p z : ℝ} (_hp0 : 0 < p) (hp1 : p ≤ 1)
    (hz : |z| * (1 - p) < 1) :
    HasSum (fun k : ℕ => (1 - p) ^ k * p * z ^ (k + 1)) (p * z / (1 - (1 - p) * z)) := by
  have hnorm : ‖(1 - p) * z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p), mul_comm]
    exact hz
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have hmul := hgeom.mul_left (p * z)
  have hval : p * z * (1 - (1 - p) * z)⁻¹ = p * z / (1 - (1 - p) * z) := by
    rw [div_eq_mul_inv]
  rw [hval] at hmul
  convert hmul using 1
  ext k
  rw [mul_pow, pow_succ]
  ring

/-- Exact second moment of the geometric draw count `τ`:
`𝔼[τ²] = ∑_{k ≥ 0} (k + 1)² (1 - p)^k p = (2 - p) / p²`. -/
theorem rejectionSecondMoment_hasSum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - p) ^ k * p) ((2 - p) / p ^ 2) := by
  set r : ℝ := 1 - p
  have hr0 : 0 ≤ r := by unfold r; linarith
  have hr1 : r < 1 := by unfold r; linarith
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm).mul_left (2 : ℝ)
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hcomb := (h2.sub h1).mul_right p
  have hval : (2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1)) * p = (2 - p) / p ^ 2 := by
    have h1r : 1 - r = p := by unfold r; ring
    have hne : p ≠ 0 := hp0.ne'
    rw [h1r]
    field_simp [hne]
    ring
  rw [hval] at hcomb
  convert hcomb using 1
  ext k
  have hc2 : (2 : ℝ) * ((k + 2).choose 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have hnat : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      have hdvd : 2 ∣ (k + 2) * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨(m + 1) * (k + 1), by rw [hm]; ring⟩
        · exact ⟨(k + 2) * (m + 1), by rw [hm]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    exact_mod_cast hnat
  have hc1 : ((k + 1).choose 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by simp [Nat.choose_one_right]
  rw [show (2 : ℝ) * ((k + 2).choose 2 * r ^ k) - (k + 1).choose 1 * r ^ k =
      ((2 : ℝ) * ((k + 2).choose 2 : ℝ) - ((k + 1).choose 1 : ℝ)) * r ^ k by ring, hc2, hc1]
  push_cast
  ring

/-- Exact variance of the geometric draw count `τ`: `𝔼[τ²] - 𝔼[τ]² = (1 - p) / p²`. -/
theorem rejectionVariance_eq {p : ℝ} (hp : p ≠ 0) :
    (2 - p) / p ^ 2 - (1 / p) ^ 2 = (1 - p) / p ^ 2 := by
  field_simp [hp]
  ring

/-- Exponential tail bound for rejection sampling: `P(τ > K) = (1 - p)^K ≤ exp(-p K)`. -/
theorem tailProb_le_exp {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    tailProb p k ≤ Real.exp (-p * (k : ℝ)) := by
  unfold tailProb
  have hstep : 1 - p ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  calc
    (1 - p) ^ k ≤ Real.exp (-p) ^ k := pow_le_pow_left₀ (by linarith) hstep k
    _ = Real.exp ((k : ℝ) * (-p)) := (Real.exp_nat_mul (-p) k).symm
    _ = Real.exp (-p * (k : ℝ)) := by congr 1; ring

/-! ### Sharper three-lobe (`d ∈ {0, ±1}`) analytic acceptance floor -/

/-- Three-lobe quadrant lower bound (reusing `Quadrant.quadrant_split`): for all `N = 2^n ≥ 2`,
`P(Q) ≥ ½ q_s(0) + (½ - 1/N) (q_s(1) + q_s(-1))`. -/
theorem quadrant_ge_three_lobes (narrow : ℕ) (shift : ℝ) (hn : 1 ≤ narrow) :
    (1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - shift) +
      ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
        (fejer (2 ^ narrow) ((1 : ℝ) - shift) +
          fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - shift)) ≤
      quadrantSum narrow shift / ((2 ^ narrow : ℕ) : ℝ) := by
  set H : ℕ := 2 ^ (narrow - 1)
  set N : ℕ := 2 ^ narrow
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.two_pow_pos narrow)
  have hN2 : N = 2 * H := by
    unfold N H
    rw [← pow_succ', show narrow - 1 + 1 = narrow by omega]
  have hsplit := quadrant_split narrow shift hn
  dsimp only at hsplit
  rw [hsplit]
  by_cases hH1 : H = 1
  · have hNval : N = 2 := by rw [hN2, hH1]
    have hempty : Finset.Ico 1 H = ∅ := by rw [hH1]; simp
    have hcoeff0 : ((1 / 2 : ℝ) - (N : ℝ)⁻¹) = 0 := by rw [hNval]; norm_num
    rw [hempty, Finset.sum_empty, add_zero, hcoeff0, zero_mul, add_zero]
    rw [show 2 ^ narrow = 2 from hNval, show 2 ^ (narrow - 1) = 1 from hH1]
    rw [show N = 2 from hNval]
    push_cast
    exact le_of_eq (by ring)
  · have hH2 : 2 ≤ H := by
      have := Nat.two_pow_pos (narrow - 1); omega
    have hmem : 1 ∈ Finset.Ico 1 H := Finset.mem_Ico.mpr ⟨le_rfl, hH2⟩
    have hterm_nn : ∀ d ∈ Finset.Ico 1 H,
        0 ≤ ((H - d : ℕ) : ℝ) *
          (fejer N ((d : ℝ) - shift) + fejer N ((((N - d : ℕ) : ℝ)) - shift)) :=
      fun d _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hge1 :
        ((H - 1 : ℕ) : ℝ) *
            (fejer N (((1 : ℕ) : ℝ) - shift) + fejer N ((((N - 1 : ℕ) : ℝ)) - shift)) ≤
          ∑ d ∈ Finset.Ico 1 H,
            ((H - d : ℕ) : ℝ) *
              (fejer N ((d : ℝ) - shift) + fejer N ((((N - d : ℕ) : ℝ)) - shift)) :=
      Finset.single_le_sum hterm_nn hmem
    rw [Nat.cast_one] at hge1
    have hHdiv : (H : ℝ) / (N : ℝ) = 1 / 2 := by
      rw [hN2]; push_cast
      have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
      field_simp [hHpos.ne']
    have hH1div : ((H - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / 2 - (N : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one, sub_div, hHdiv,
        show (1 : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ by rw [one_div]]
    rw [le_div_iff₀ hNpos]
    have hlhs :
        ((1 / 2 : ℝ) * fejer N ((0 : ℝ) - shift) +
          ((1 / 2 : ℝ) - (N : ℝ)⁻¹) *
            (fejer N ((1 : ℝ) - shift) + fejer N ((((N - 1 : ℕ) : ℝ)) - shift))) * (N : ℝ) =
        (H : ℝ) * fejer N ((0 : ℝ) - shift) +
          ((H - 1 : ℕ) : ℝ) *
            (fejer N ((1 : ℝ) - shift) + fejer N ((((N - 1 : ℕ) : ℝ)) - shift)) := by
      have hN2r : (N : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hN2
      rw [hN2r, Nat.cast_sub (by omega : 1 ≤ H)]
      have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hH0]
      ring
    rw [hlhs]
    linarith

/-- Sharper three-lobe lower bound on every retained rectangle (`narrow ≤ wide`). -/
theorem rectangle_ge_three_lobes (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    (1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - shift) +
      ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
        (fejer (2 ^ narrow) ((1 : ℝ) - shift) +
          fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - shift)) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) :=
  le_trans (quadrant_ge_three_lobes narrow shift hn)
    (rectangle_ge_quadrant wide narrow shift hge hn)

/-- Concavity chord lower bound for `sin(π s)` on `s ∈ [1/4, 3/8]`. -/
private lemma sin_pi_ge_chord {s : ℝ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 3 / 8) :
    (1 - (s - 1 / 4) / (1 / 8)) * (Real.sqrt 2 / 2) +
      ((s - 1 / 4) / (1 / 8)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ≤
      Real.sin (Real.pi * s) := by
  let t : ℝ := (s - 1 / 4) / (1 / 8)
  have ht0 : 0 ≤ t := by unfold t; linarith
  have ht1 : 0 ≤ 1 - t := by unfold t; linarith
  have htsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) * (Real.pi / 4) + t * (3 * Real.pi / 8) = Real.pi * s := by
    unfold t; ring
  have ha : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hb : 3 * Real.pi / 8 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 ha hb ht1 ht0 htsum
  simp only [smul_eq_mul] at hconc
  rw [hcomb, Real.sin_pi_div_four, sin_three_pi_div_eight] at hconc
  exact hconc

/-- For every `N = 2^n ≥ 4` (`2 ≤ narrow`) and every schedule level `1 ≤ L ≤ 6`,
the three-lobe quadrant lower bound strictly exceeds `0.374`. -/
theorem quadrant_three_lobes_gt_374 (narrow L : ℕ) (hn : 2 ≤ narrow)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    (374 / 1000 : ℝ) <
      (1 / 2 : ℝ) * fejer (2 ^ narrow) ((0 : ℝ) - scheduleShift L) +
        ((1 / 2 : ℝ) - ((2 ^ narrow : ℕ) : ℝ)⁻¹) *
          (fejer (2 ^ narrow) ((1 : ℝ) - scheduleShift L) +
            fejer (2 ^ narrow) ((((2 ^ narrow - 1 : ℕ) : ℝ)) - scheduleShift L)) := by
  set N : ℕ := 2 ^ narrow
  set s : ℝ := scheduleShift L
  have hN4 : 4 ≤ N := by
    unfold N
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ narrow := Nat.pow_le_pow_right (by decide) hn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs_lo : (1 / 4 : ℝ) ≤ s := by
    unfold s scheduleShift
    have : (10 : ℝ) ≤ (L : ℝ) + 9 := by exact_mod_cast (show 10 ≤ L + 9 by omega)
    push_cast; linarith
  have hs_hi : s ≤ (3 / 8 : ℝ) := by
    unfold s scheduleShift
    have : (L : ℝ) + 9 ≤ 15 := by exact_mod_cast (show L + 9 ≤ 15 by omega)
    push_cast; linarith
  have hsin_s_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hN_half : (2 : ℝ) ≤ (N : ℝ) / 2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    linarith
  have hq0 : Real.sin (Real.pi * s) ^ 2 / (Real.pi * s) ^ 2 < fejer N ((0 : ℝ) - s) := by
    have h := fejer_gt_sinc_sq (N := N) (δ := 0 - s) (by omega)
      (by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith)
      (by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith)
      (by rw [zero_sub, mul_neg, Real.sin_neg, neg_ne_zero]; exact hsin_s_pos.ne')
    rw [Real.sinc_of_ne_zero (by nlinarith [Real.pi_pos]), div_pow, zero_sub, mul_neg,
      Real.sin_neg, neg_sq, neg_sq] at h
    rw [zero_sub]
    exact h
  have hq1 : Real.sin (Real.pi * s) ^ 2 / (Real.pi * (1 - s)) ^ 2 < fejer N ((1 : ℝ) - s) := by
    have hsin1 : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
      rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
    have h := fejer_gt_sinc_sq (N := N) (δ := 1 - s) (by omega)
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [hsin1]; exact hsin_s_pos.ne')
    rw [Real.sinc_of_ne_zero (by nlinarith [Real.pi_pos]), hsin1, div_pow] at h
    exact h
  have hqm1 : Real.sin (Real.pi * s) ^ 2 / (Real.pi * (1 + s)) ^ 2 <
      fejer N ((((N - 1 : ℕ) : ℝ)) - s) := by
    have heq : fejer N ((((N - 1 : ℕ) : ℝ)) - s) = fejer N ((-1 : ℝ) - s) := by
      rw [show ((-1 : ℝ) - s) = ((((N - 1 : ℕ) : ℝ)) - s) - (N : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring]
      exact (fejer_sub_size N _).symm
    have hsinm1 : Real.sin (Real.pi * (-1 - s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
      rw [show (-1 : ℝ) - s = ((-1 : ℤ) : ℝ) + (-s) by push_cast; ring,
        sin_sq_integer_shift (-1) (-s), mul_neg, Real.sin_neg, neg_sq]
    have hsinm1_ne : Real.sin (Real.pi * (-1 - s)) ≠ 0 := by
      intro hz; have : Real.sin (Real.pi * s) ^ 2 = 0 := by rw [← hsinm1, hz]; norm_num
      linarith [sq_pos_of_pos hsin_s_pos]
    have h := fejer_gt_sinc_sq (N := N) (δ := -1 - s) (by omega)
      (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
      hsinm1_ne
    rw [Real.sinc_of_ne_zero (by nlinarith [Real.pi_pos]), div_pow, hsinm1] at h
    have hneg : (Real.pi * (-1 - s)) ^ 2 = (Real.pi * (1 + s)) ^ 2 := by ring
    rw [hneg] at h
    linarith [heq]
  have hcoeff : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) - (N : ℝ)⁻¹ := by
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have : (N : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    linarith
  have hcomb :
      Real.sin (Real.pi * s) ^ 2 / Real.pi ^ 2 *
          (1 / (2 * s ^ 2) + 1 / (4 * (1 - s) ^ 2) + 1 / (4 * (1 + s) ^ 2)) <
        (1 / 2 : ℝ) * fejer N ((0 : ℝ) - s) +
          ((1 / 2 : ℝ) - (N : ℝ)⁻¹) *
            (fejer N ((1 : ℝ) - s) + fejer N ((((N - 1 : ℕ) : ℝ)) - s)) := by
    have hnn : 0 ≤ fejer N ((1 : ℝ) - s) + fejer N ((((N - 1 : ℕ) : ℝ)) - s) :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlhs :
        Real.sin (Real.pi * s) ^ 2 / Real.pi ^ 2 *
            (1 / (2 * s ^ 2) + 1 / (4 * (1 - s) ^ 2) + 1 / (4 * (1 + s) ^ 2)) =
          (1 / 2 : ℝ) * (Real.sin (Real.pi * s) ^ 2 / (Real.pi * s) ^ 2) +
            (1 / 4 : ℝ) * (Real.sin (Real.pi * s) ^ 2 / (Real.pi * (1 - s)) ^ 2 +
              Real.sin (Real.pi * s) ^ 2 / (Real.pi * (1 + s)) ^ 2) := by
      have hsne : s ≠ 0 := by linarith
      have h1sne : 1 - s ≠ 0 := by linarith
      have h1psne : 1 + s ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, hsne, h1sne, h1psne]
      ring
    rw [hlhs]
    nlinarith [hq0, hq1, hqm1, hcoeff, hnn]
  have hy0_lb : (7071067 / 10000000 : ℝ) < Real.sqrt 2 / 2 := by
    have hsq : ((7071067 / 10000000 : ℝ) * 2) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq
    linarith
  have hy1_lb : (9238795 / 10000000 : ℝ) < Real.sqrt (2 + Real.sqrt 2) / 2 := by
    have hs2 : (1414213562 / 1000000000 : ℝ) < Real.sqrt 2 := by
      have hsq : (1414213562 / 1000000000 : ℝ) ^ 2 < 2 := by norm_num
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      exact (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq
    have hsq : ((9238795 / 10000000 : ℝ) * 2) ^ 2 < 2 + Real.sqrt 2 := by linarith [hs2]
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 + Real.sqrt 2)] at hsq
    have := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq
    linarith
  have hpi_ub : Real.pi < (31415927 / 10000000 : ℝ) := by
    have := Real.pi_lt_d20; linarith
  have hchord := sin_pi_ge_chord hs_lo hs_hi
  have hnum_lb :
      (1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
        ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ) ≤
        Real.sin (Real.pi * s) := by
    have h1 : 0 ≤ 1 - (s - 1 / 4) / (1 / 8) := by linarith
    have h2 : 0 ≤ (s - 1 / 4) / (1 / 8) := by linarith
    nlinarith [hchord, hy0_lb, hy1_lb]
  have hbase :
      (374 / 1000 : ℝ) <
        ((1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
          ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ)) ^ 2 /
          (31415927 / 10000000 : ℝ) ^ 2 *
          (1 / (2 * s ^ 2) + 1 / (4 * (1 - s) ^ 2) + 1 / (4 * (1 + s) ^ 2)) := by
    have hL : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [s, scheduleShift]
  have hmono :
      ((1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
        ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ)) ^ 2 /
        (31415927 / 10000000 : ℝ) ^ 2 ≤
      Real.sin (Real.pi * s) ^ 2 / Real.pi ^ 2 := by
    have hc_pos : 0 ≤ (1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
        ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ) := by linarith
    have hsq1 :
        ((1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
          ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ)) ^ 2 ≤
        Real.sin (Real.pi * s) ^ 2 := pow_le_pow_left₀ hc_pos hnum_lb 2
    have hsq2 : Real.pi ^ 2 ≤ (31415927 / 10000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le hpi_ub.le 2
    calc
      ((1 - (s - 1 / 4) / (1 / 8)) * (7071067 / 10000000 : ℝ) +
          ((s - 1 / 4) / (1 / 8)) * (9238795 / 10000000 : ℝ)) ^ 2 /
          (31415927 / 10000000 : ℝ) ^ 2 ≤
        Real.sin (Real.pi * s) ^ 2 / (31415927 / 10000000 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq1 (by norm_num)
      _ ≤ Real.sin (Real.pi * s) ^ 2 / Real.pi ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos Real.pi_pos) hsq2
  have hfac_pos : 0 < 1 / (2 * s ^ 2) + 1 / (4 * (1 - s) ^ 2) + 1 / (4 * (1 + s) ^ 2) := by
    positivity
  linarith [hcomb, hbase, mul_le_mul_of_nonneg_right hmono hfac_pos.le]

end

end BotgeLean
