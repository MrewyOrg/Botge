/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.MsbCorrelation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Rejection sampling (Theorem 4.2 and Proposition 4.3)

The acceptance probability `p_A(M_b, M_o) = ∑_{(x_b, x_o) ∈ A} P(x_b, x_o)` is defined directly
from the Born law of the circuit, with `A = {x_b < M_b} × {x_o < M_o}`. This file proves:

* monotonicity in the retained sizes and `p_A(N_b, N_o) = 1`;
* the quadrant identity `P(Q) = (1 + c) / 4` at every pair of widths and every coupling, so every
  rectangle containing the lower-half quadrant `Q` accepts with probability at least `(1 + c) / 4`;
* for the schedule, `p_A ≥ 1/4 + sin²(π/19) / (u_L N_min) > 1/4`, with `p_A ≥ 1/2` when either
  register is retained in full and `p_A = 1` when both are;
* the finite first-acceptance law, almost-sure termination, `E[τ] = 1 / p_A < 4`, the 256-trial
  tail and the accepted law `P(x) / p_A`;
* the reductions behind the 414-configuration certificate (`prop:certificate`).
-/

open Finset

namespace BotgeLean

@[expose] public section

/-- Acceptance probability `p_A(M_b, M_o)` of the rectangle `{x_b < M_b} × {x_o < M_o}`. -/
noncomputable def acceptance (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → Fin nb ⊕ Fin no → ℝ)
    (Mb Mo : ℕ) : ℝ :=
  ∑ x with (finFunctionFinEquiv x.1 : ℕ) < Mb ∧ (finFunctionFinEquiv x.2 : ℕ) < Mo,
    jointLaw nb no φ J x

/-- Smallest canonical retained size `M^min(n) = 2^{n-1} + 1` at width `n`. -/
def mMin (n : ℕ) : ℕ := 2 ^ (n - 1) + 1

/-- Joint Born probabilities are nonnegative. -/
theorem jointLaw_nonneg (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ) (x) :
    0 ≤ jointLaw nb no φ J x := born_nonneg _ _ _

/-- Joint Born probabilities sum to `1`. -/
theorem sum_jointLaw (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ) :
    ∑ x, jointLaw nb no φ J x = 1 := by
  rw [← sum_born φ J, ← (Equiv.sumArrowEquivProdArrow (Fin nb) (Fin no) (Fin 2)).symm.sum_comp]
  rfl

/-- Theorem 4.2: `p_A` is nondecreasing in each retained size. -/
theorem thm_4_2_monotonicity (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (Mb Mo Mb' Mo' : ℕ) (hMb : Mb ≤ Mb') (hMo : Mo ≤ Mo') :
    acceptance nb no φ J Mb Mo ≤ acceptance nb no φ J Mb' Mo' :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h ↦ ⟨h.1.trans_le hMb, h.2.trans_le hMo⟩)
    (fun x _ _ ↦ jointLaw_nonneg _ _ _ _ x)

/-- Theorem 4.2: full power-of-two domains accept every outcome, `p_A(N_b, N_o) = 1`. -/
theorem thm_4_2_full_domain (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ) :
    acceptance nb no φ J (2 ^ nb) (2 ^ no) = 1 := by
  rw [acceptance, Finset.filter_true_of_mem fun x _ ↦
    ⟨(finFunctionFinEquiv x.1).isLt, (finFunctionFinEquiv x.2).isLt⟩, sum_jointLaw]

/-- Acceptance probabilities are at most `1`. -/
theorem acceptance_le_one (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ) (Mb Mo : ℕ) :
    acceptance nb no φ J Mb Mo ≤ 1 := by
  rw [← sum_jointLaw nb no φ J]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x _ _ ↦ jointLaw_nonneg _ _ _ _ x)

/-- Theorem 4.2: the lower-half quadrant has probability `P(Q) = (1 + c) / 4` at every pair of
widths and every coupling. -/
theorem thm_4_2_quadrant (n m : ℕ) (u : ℝ) :
    acceptance (n + 1) (m + 1) (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u) (2 ^ n) (2 ^ m) =
      (1 + msbCorr n m u) / 4 := by
  have hlaw := thm_3_3_msb_law n m (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u) 0 0
  simp only [spin_zero, mul_one, one_mul] at hlaw
  rw [msbCorr, ← hlaw, pushPair, acceptance]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, msb,
    finFunctionFinEquiv_lt_half_iff]

/-- Theorem 4.2: every rectangle containing the quadrant accepts with probability at least
`(1 + c) / 4`. -/
theorem thm_4_2_quadrant_floor (n m : ℕ) (u : ℝ) (Mb Mo : ℕ) (hMb : 2 ^ n ≤ Mb)
    (hMo : 2 ^ m ≤ Mo) :
    (1 + msbCorr n m u) / 4 ≤
      acceptance (n + 1) (m + 1) (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u) Mb Mo := by
  rw [← thm_4_2_quadrant]
  exact thm_4_2_monotonicity _ _ _ _ _ _ _ _ hMb hMo

/-- For the schedule, the MSB correlation is at least `sin²(π/19) / η`. -/
theorem schedule_msbCorr_floor (n m L : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    Real.sin (Real.pi / 19) ^ 2 / msbPhase n m (uL L) ≤ msbCorr n m (uL L) := by
  obtain ⟨hu, hupi⟩ := uL_bounds L hL1 hL6
  obtain ⟨hb, ho⟩ := msb_den_pos n m (uL L) hu hupi
  have hη : 0 < msbPhase n m (uL L) := by
    unfold msbPhase
    positivity
  have hs : Real.sin (Real.pi / 19) ^ 2 ≤ Real.sin (msbPhase n m (uL L)) ^ 2 :=
    schedule_msb_sin_sq L (min (n + 1) (m + 1)) hL1 hL6 (by omega)
  have hterm (w : ℕ) (hpos : 0 < Real.sin (2 * msbPhase n m (uL L) / 2 ^ w)) :
      Real.sin (msbPhase n m (uL L)) ^ 2 / (2 * msbPhase n m (uL L)) ≤
        Real.sin (msbPhase n m (uL L)) ^ 2 /
          (2 ^ w * Real.sin (2 * msbPhase n m (uL L) / 2 ^ w)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    calc (2 : ℝ) ^ w * Real.sin (2 * msbPhase n m (uL L) / 2 ^ w)
        ≤ 2 ^ w * (2 * msbPhase n m (uL L) / 2 ^ w) := by
          gcongr
          exact (Real.sin_lt (by positivity)).le
      _ = 2 * msbPhase n m (uL L) := by field_simp
  rw [thm_3_3_msb_corr n m _ hu hupi]
  calc Real.sin (Real.pi / 19) ^ 2 / msbPhase n m (uL L)
      ≤ Real.sin (msbPhase n m (uL L)) ^ 2 / msbPhase n m (uL L) :=
        div_le_div_of_nonneg_right hs hη.le
    _ = Real.sin (msbPhase n m (uL L)) ^ 2 / (2 * msbPhase n m (uL L)) +
          Real.sin (msbPhase n m (uL L)) ^ 2 / (2 * msbPhase n m (uL L)) := by
        field_simp
        ring
    _ ≤ _ := add_le_add (hterm (n + 1) hb) (hterm (m + 1) ho)

/-- Theorem 4.2 (`eq:analytic-floor`): for the schedule, every rectangle containing the
quadrant has `p_A ≥ 1/4 + sin²(π/19) / (u_L N_min) > 1/4`. -/
theorem thm_4_2_analytic_floor (n m L : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (Mb Mo : ℕ)
    (hMb : 2 ^ n ≤ Mb) (hMo : 2 ^ m ≤ Mo) :
    let pA := acceptance (n + 1) (m + 1) (-(Real.pi / 4)) (coupling (n + 1) (m + 1) (uL L))
      Mb Mo
    1 / 4 + Real.sin (Real.pi / 19) ^ 2 / (uL L * 2 ^ min (n + 1) (m + 1)) ≤ pA ∧
      1 / 4 < pA := by
  intro pA
  obtain ⟨hu, -⟩ := uL_bounds L hL1 hL6
  have hf := thm_4_2_quadrant_floor n m (uL L) Mb Mo hMb hMo
  have hc := schedule_msbCorr_floor n m L hL1 hL6
  have hsin : 0 < Real.sin (Real.pi / 19) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hη : 0 < msbPhase n m (uL L) := by
    unfold msbPhase
    positivity
  have heq : Real.sin (Real.pi / 19) ^ 2 / (uL L * 2 ^ min (n + 1) (m + 1)) =
      Real.sin (Real.pi / 19) ^ 2 / msbPhase n m (uL L) / 4 := by
    unfold msbPhase
    field_simp
  have hpos : 0 < Real.sin (Real.pi / 19) ^ 2 / msbPhase n m (uL L) := by positivity
  constructor
  · rw [heq]
    linarith
  · linarith

/-- Theorem 4.2: a register retained in full gives `p_A ≥ 1/2`, and two give `p_A = 1`. -/
theorem thm_4_2_full_register (n m : ℕ) (u : ℝ) (Mb Mo : ℕ) (hMb : 2 ^ n ≤ Mb)
    (hMo : 2 ^ m ≤ Mo) :
    let pA := acceptance (n + 1) (m + 1) (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u) Mb Mo
    (Mb = 2 ^ (n + 1) ∨ Mo = 2 ^ (m + 1) → 1 / 2 ≤ pA) ∧
      (Mb = 2 ^ (n + 1) → Mo = 2 ^ (m + 1) → pA = 1) := by
  intro pA
  refine ⟨?_, fun hb ho ↦ by simp only [pA]; rw [hb, ho, thm_4_2_full_domain]⟩
  rintro (hb | ho)
  · rw [← thm_3_3_overlay_lower_half (n + 1) m _ (coupling (n + 1) (m + 1) u)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
      (fun x _ _ ↦ jointLaw_nonneg _ _ _ _ x)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hb ▸ (finFunctionFinEquiv x.1).isLt, hx.trans_le hMo⟩
  · rw [← thm_3_3_base_lower_half n (m + 1) _ (coupling (n + 1) (m + 1) u)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
      (fun x _ _ ↦ jointLaw_nonneg _ _ _ _ x)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.trans_le hMb, ho ▸ (finFunctionFinEquiv x.2).isLt⟩

/-- Theorem 4.2 (`eq:finite-law`): accepting `x` within the first `K` trials has probability
`∑_{k < K} (1 - p_A)^k P(x) = [1 - (1 - p_A)^K] P(x) / p_A`. -/
theorem thm_4_2_finite_law (pA Px : ℝ) (hp0 : 0 < pA) (K : ℕ) :
    ∑ k ∈ range K, (1 - pA) ^ k * Px = (1 - (1 - pA) ^ K) * (Px / pA) := by
  rw [← Finset.sum_mul, geom_sum_eq (by intro h; linarith),
    show (1 - pA - 1) = -pA by ring]
  field_simp
  ring

/-- Theorem 4.2: almost-sure termination `∑_{k ≥ 1} (1 - p)^{k-1} p = 1`. -/
theorem thm_4_2_termination (pA : ℝ) (hp0 : 0 < pA) (hp1 : pA ≤ 1) :
    ∑' k : ℕ, (1 - pA) ^ k * pA = 1 := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel,
    inv_mul_cancel₀ hp0.ne']

/-- Theorem 4.2: `E[τ] = ∑_{k ≥ 0} (1 - p)^k = 1 / p`, and `E[τ] < 4` above the floor. -/
theorem thm_4_2_expected_tau (pA : ℝ) (hp0 : 0 < pA) (hp1 : pA ≤ 1) :
    (∑' k : ℕ, (1 - pA) ^ k) = 1 / pA ∧ (1 / 4 < pA → (∑' k : ℕ, (1 - pA) ^ k) < 4) := by
  have hsum : (∑' k : ℕ, (1 - pA) ^ k) = 1 / pA := by
    rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel, one_div]
  refine ⟨hsum, fun h4 ↦ ?_⟩
  rw [hsum, div_lt_iff₀ hp0]
  linarith

/-- Theorem 4.2: the 256-trial exhaustion probability is below `(3/4)^256 < 1.04 × 10⁻³²`. -/
theorem thm_4_2_tail (pA : ℝ) (hp : 1 / 4 < pA) (hp1 : pA ≤ 1) :
    (1 - pA) ^ 256 < (3 / 4 : ℝ) ^ 256 ∧ (3 / 4 : ℝ) ^ 256 < 104 / 10 ^ 34 := by
  refine ⟨pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num), by norm_num⟩

/-- Theorem 4.2 (`eq:cond-law`): the accepted outcome follows `P(X_τ = x) = P(x) / p_A`. -/
theorem thm_4_2_cond_law (pA Px : ℝ) (hp0 : 0 < pA) (hp1 : pA ≤ 1) :
    (∑' k : ℕ, (1 - pA) ^ k * Px) = Px / pA := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel,
    ← div_eq_inv_mul]

/-- Theorem 4.2 for the schedule at every pair of widths: on any rectangle containing the
quadrant, the stopping-time series sums to `1`, has mean `1 / p_A < 4`, 256-trial tail below
`(3/4)^256`, and accepted law `P(x) / p_A`. -/
theorem thm_4_2_rejection_schedule (n m L : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (Mb Mo : ℕ)
    (hMb : 2 ^ n ≤ Mb) (hMo : 2 ^ m ≤ Mo) (x : (Fin (n + 1) → Fin 2) × (Fin (m + 1) → Fin 2)) :
    let J := coupling (n + 1) (m + 1) (uL L)
    let pA := acceptance (n + 1) (m + 1) (-(Real.pi / 4)) J Mb Mo
    let Px := jointLaw (n + 1) (m + 1) (-(Real.pi / 4)) J x
    (∑' k : ℕ, (1 - pA) ^ k * pA = 1) ∧
      (∑' k : ℕ, (1 - pA) ^ k) = 1 / pA ∧
      (∑' k : ℕ, (1 - pA) ^ k) < 4 ∧
      (1 - pA) ^ 256 < (3 / 4 : ℝ) ^ 256 ∧
      (3 / 4 : ℝ) ^ 256 < 104 / 10 ^ 34 ∧
      (∑' k : ℕ, (1 - pA) ^ k * Px) = Px / pA := by
  intro J pA Px
  obtain ⟨-, h4⟩ := thm_4_2_analytic_floor n m L hL1 hL6 Mb Mo hMb hMo
  have hp0 : 0 < pA := by linarith
  have hp1 : pA ≤ 1 := acceptance_le_one (n + 1) (m + 1) (-(Real.pi / 4)) J Mb Mo
  obtain ⟨hexp, hlt4⟩ := thm_4_2_expected_tau pA hp0 hp1
  obtain ⟨htail, hbound⟩ := thm_4_2_tail pA h4 hp1
  exact ⟨thm_4_2_termination pA hp0 hp1, hexp, hlt4 h4, htail, hbound,
    thm_4_2_cond_law pA Px hp0 hp1⟩

/-- Proposition 4.3: the certificate's reductions. A sweep that certifies `p_A ≥ p_min > 0` for
every configuration bounds `E[τ] ≤ 1 / p_min` and the 256-trial tail by `(1 - p_min)^256`. -/
theorem prop_4_3_reduction (pA pMin : ℝ) (hmin : 0 < pMin) (hp : pMin ≤ pA) (hp1 : pA ≤ 1) :
    1 / pA ≤ 1 / pMin ∧ (1 - pA) ^ 256 ≤ (1 - pMin) ^ 256 :=
  ⟨one_div_le_one_div_of_le hmin hp,
    pow_le_pow_left₀ (by linarith) (by linarith) 256⟩

end

end BotgeLean
