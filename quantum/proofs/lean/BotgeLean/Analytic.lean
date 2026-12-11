/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Acceptance
public import BotgeLean.Quadrant
public import BotgeLean.Rejection
public import BotgeLean.Sampling
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Analytic floor of the acceptance probability

`sin x / x` decreases on `(0, π)`, so every schedule shift is at least the
Fejér value of the shift `3/8`. The central bin is at least half of that
value, and the paper's numeric floor follows.
-/

namespace BotgeLean

@[expose] public section

/-- Derivative of `sin x / x` away from zero. -/
theorem hasDerivAt_sin_div (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (Real.sin / id)
      ((Real.cos x * id x - Real.sin x * 1) / id x ^ 2) x :=
  (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx

/-- The numerator of that derivative is negative on `(0, π)`. -/
theorem sin_div_num_neg {x : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) :
    x * Real.cos x - Real.sin x < 0 := by
  by_cases hhalf : x < Real.pi / 2
  · have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩
    have htan : x * Real.cos x < Real.sin x := by
      have hlt : x < Real.tan x := Real.lt_tan hx0 hhalf
      rw [Real.tan_eq_sin_div_cos] at hlt
      exact (lt_div_iff₀ hcos).mp hlt
    linarith
  · have hhalf' : Real.pi / 2 ≤ x := le_of_not_gt hhalf
    have hwide : x ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
    have hcos : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hhalf' hwide
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
    have hmul : x * Real.cos x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx0.le hcos
    linarith

/-- `sinc` is strictly decreasing on `(0, π)`. -/
theorem sinc_strictAnti : StrictAntiOn Real.sinc (Set.Ioo 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    (Continuous.continuousOn Real.continuous_sinc) ?_
  intro x hx
  rw [interior_Ioo] at hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hderiv := hasDerivAt_sin_div x hx0
  have hnum := sin_div_num_neg hx.1 hx.2
  have hnum' : Real.cos x * id x - Real.sin x * 1 < 0 := by
    simpa [mul_comm, mul_one] using hnum
  have hden : 0 < id x ^ 2 := by
    rw [pow_two]
    exact mul_pos hx.1 hx.1
  have hagree : Real.sinc =ᶠ[nhds x] (Real.sin / id) := by
    filter_upwards [eventually_ne_nhds hx0] with t ht
    rw [Pi.div_apply]
    exact Real.sinc_of_ne_zero ht
  rw [hagree.deriv_eq, hderiv.deriv]
  exact div_neg_of_neg_of_pos hnum' hden

/-- A smaller positive angle has a larger sinc value. -/
theorem sinc_anti {u v : ℝ} (hu : 0 < u) (hv : v < Real.pi) (huv : u ≤ v) :
    Real.sinc v ≤ Real.sinc u := by
  rcases huv.eq_or_lt with rfl | hlt
  · rfl
  · exact le_of_lt (sinc_strictAnti
      (show u ∈ Set.Ioo 0 Real.pi from ⟨hu, lt_of_le_of_lt huv hv⟩)
      (show v ∈ Set.Ioo 0 Real.pi from ⟨lt_of_lt_of_le hu huv, hv⟩) hlt)

/-- The central Fejér weight is the squared sinc of the same angle, enlarged
by replacing `π s` with the smaller `N sin(π s / N)`. -/
theorem fejer_zero_gt_sinc {N : ℕ} {s : ℝ} (hN : 2 ≤ N) (hs0 : 0 < s)
    (hs1 : s < 1) :
    (Real.sinc (Real.pi * s)) ^ 2 < fejer N ((0 : ℝ) - s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : 0 < Real.pi * s := mul_pos hpi hs0
  have hsin : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi harg (by nlinarith [hpi])
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hsmall : N * Real.sin (Real.pi * s / N) < Real.pi * s := by
    have hrej := (thm_rejection (N := N) (s := s) hN hs0 hs1).1
    simpa [mul_comm] using hrej
  have hpos : 0 < N * Real.sin (Real.pi * s / N) := by
    have hfrac : 0 < Real.pi * s / N := div_pos harg hNpos
    have hlt : Real.pi * s / N < Real.pi := by
      rw [div_lt_iff₀ hNpos]
      exact mul_lt_mul_of_pos_left (thm_rejection hN hs0 hs1).2 hpi
    exact mul_pos hNpos (Real.sin_pos_of_pos_of_lt_pi hfrac hlt)
  have hquot : Real.sin (Real.pi * s) / (Real.pi * s) <
      Real.sin (Real.pi * s) / (N * Real.sin (Real.pi * s / N)) := by
    exact div_lt_div_of_pos_left hsin hpos hsmall
  have hsq : (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 <
      (Real.sin (Real.pi * s) /
        (N * Real.sin (Real.pi * s / N))) ^ 2 := by
    have hleft : 0 ≤ Real.sin (Real.pi * s) / (Real.pi * s) := le_of_lt
      (div_pos hsin harg)
    exact pow_lt_pow_left₀ hquot hleft (by norm_num)
  have hfejer : fejer N ((0 : ℝ) - s) =
      (Real.sin (Real.pi * s) /
        ((N : ℝ) * Real.sin (Real.pi * s / N))) ^ 2 := by
    unfold fejer
    have hneg : (0 : ℝ) - s = -s := by rw [zero_sub]
    rw [hneg, mul_neg, Real.sin_neg]
    have hsin : Real.sin (-(Real.pi * s) / (N : ℝ)) =
        -Real.sin (Real.pi * s / N) := by
      rw [show -(Real.pi * s) / (N : ℝ) = -(Real.pi * s / N) from
        neg_div _ _]
      exact Real.sin_neg _
    rw [hsin, mul_neg, neg_div_neg_eq]
  rw [Real.sinc_of_ne_zero harg.ne', hfejer]
  exact hsq

/-- The nonnegative quadrant keeps at least half the central weight. -/
theorem quadrant_ge_half {narrow : ℕ} {shift : ℝ} (hn : 1 ≤ narrow) :
    fejer (2 ^ narrow) ((0 : ℝ) - shift) / 2 ≤
      quadrantSum narrow shift / ((2 ^ narrow : ℕ) : ℝ) := by
  have hsplit := quadrant_split (narrow := narrow) (shift := shift) hn
  set H : ℕ := 2 ^ (narrow - 1)
  set N : ℕ := 2 ^ narrow
  have hN : ((N : ℕ) : ℝ) = 2 * (H : ℝ) := by
    have hpow : N = 2 * H := by
      unfold N H
      have hsub : narrow - 1 + 1 = narrow := Nat.sub_add_cancel hn
      calc
        2 ^ narrow = 2 ^ (narrow - 1 + 1) := by rw [hsub]
        _ = 2 ^ (narrow - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (narrow - 1) := by ring
    rw [hpow]
    push_cast
    ring
  have htail : 0 ≤ ∑ d ∈ Finset.Ico 1 H,
      ((H - d : ℕ) : ℝ) * (fejer N ((d : ℝ) - shift) +
        fejer N (((N - d : ℕ) : ℝ) - shift)) := by
    refine Finset.sum_nonneg ?_
    intro d _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact add_nonneg (cor_sampling _ _) (cor_sampling _ _)
  have hsum : (H : ℝ) * fejer N ((0 : ℝ) - shift) ≤ quadrantSum narrow shift := by
    rw [hsplit]
    exact le_add_of_nonneg_right htail
  have hhalf : fejer N ((0 : ℝ) - shift) / 2 =
      (H : ℝ) * fejer N ((0 : ℝ) - shift) / (N : ℝ) := by
    rw [hN]
    have hHne : (H : ℝ) ≠ 0 := by
      exact_mod_cast (show H ≠ 0 from (Nat.two_pow_pos _).ne')
    field_simp [hHne]
  rw [hhalf]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)

/-- Analytic sinc floor `(1/2) * sinc²(3π/8) < rectangleMass / 2^wide`. -/
theorem acceptance_gt_sinc_floor (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) (hs0 : 0 < shift)
    (hs1 : shift ≤ (3 : ℝ) / 8) :
    (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 <
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  have hN : 2 ≤ 2 ^ narrow := by
    calc
      2 = 2 ^ 1 := by omega
      _ ≤ 2 ^ narrow := Nat.pow_le_pow_right (by omega) hn
  have hsπ : shift < 1 := lt_of_le_of_lt hs1 (by norm_num)
  have hfejer := fejer_zero_gt_sinc (N := 2 ^ narrow) (s := shift) hN hs0 hsπ
  have hangle : Real.pi * shift ≤ Real.pi * ((3 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left hs1 Real.pi_pos.le
  have hpi : 0 < Real.pi * shift := mul_pos Real.pi_pos hs0
  have htop : Real.pi * ((3 : ℝ) / 8) < Real.pi := by nlinarith [Real.pi_pos]
  have hsinc := sinc_anti hpi htop hangle
  have hpos : 0 ≤ Real.sinc (Real.pi * ((3 : ℝ) / 8)) :=
    le_of_lt (Real.sinc_pos (by
      have : |Real.pi * ((3 : ℝ) / 8)| < Real.pi := by
        rw [abs_of_pos (by nlinarith [Real.pi_pos])]
        exact htop
      exact this))
  have hsq : (Real.sinc (Real.pi * ((3 : ℝ) / 8))) ^ 2 ≤
      (Real.sinc (Real.pi * shift)) ^ 2 :=
    pow_le_pow_left₀ hpos hsinc 2
  have hhalf : (1 / 2 : ℝ) * (Real.sinc (Real.pi * ((3 : ℝ) / 8))) ^ 2 <
      fejer (2 ^ narrow) ((0 : ℝ) - shift) / 2 := by
    have hlt : (Real.sinc (Real.pi * ((3 : ℝ) / 8))) ^ 2 / 2 <
        fejer (2 ^ narrow) ((0 : ℝ) - shift) / 2 :=
      div_lt_div_of_pos_right (lt_of_le_of_lt hsq hfejer) (by norm_num)
    exact lt_of_eq_of_lt (by ring) hlt
  have hquad := quadrant_ge_half (narrow := narrow) (shift := shift) hn
  have hrect := rectangle_ge_quadrant wide narrow shift hge hn
  linarith

/-- Numeric floor `0.307495 < (1/2) * sinc²(3π/8)`. -/
theorem floor_lt_sinc_half :
    (307495 / 1000000 : ℝ) < (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 := by
  have hne : Real.pi * ((3 : ℝ) / 8) ≠ 0 := by nlinarith [Real.pi_pos]
  have hargπ : Real.pi * ((3 : ℝ) / 8) = 3 * Real.pi / 8 := by
    rw [mul_comm, div_mul_eq_mul_div]
  have heq : Real.sinc (Real.pi * ((3 : ℝ) / 8)) =
      Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8) := by
    rw [Real.sinc_of_ne_zero hne, hargπ]
  rw [heq]
  exact floor_sinc_gt

/-- Every admissible geometry sits strictly above the printed sinc floor. -/
theorem acceptance_gt_floor (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) (hs0 : 0 < shift)
    (hs1 : shift ≤ (3 : ℝ) / 8) :
    (307495 / 1000000 : ℝ) <
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) :=
  lt_trans floor_lt_sinc_half (acceptance_gt_sinc_floor wide narrow shift hge hn hs0 hs1)

/-- The reciprocal of every admissible acceptance probability is below
`3.2521`, which is the bound in the rejection theorem. -/
theorem exp_tau_lt (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) (hs0 : 0 < shift)
    (hs1 : shift ≤ (3 : ℝ) / 8) :
    1 / (rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ)) <
      (32521 / 10000 : ℝ) := by
  have hfloor := acceptance_gt_floor wide narrow shift hge hn hs0 hs1
  have hrec : 1 / (rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ)) <
      1 / (307495 / 1000000 : ℝ) := by
    exact one_div_lt_one_div_of_lt (by norm_num) hfloor
  have hbound : (1 : ℝ) / (307495 / 1000000) < 32521 / 10000 := by
    norm_num
  exact lt_trans hrec hbound

/-- Monotonicity of Born rectangle acceptance probability on `b < Mb, o < Mo`. -/
theorem bornProb_rect_mono {nb no L Mb₁ Mb₂ Mo₁ Mo₂ : ℕ}
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hb : Mb₁ ≤ Mb₂) (hb2 : Mb₂ ≤ 2 ^ nb)
    (ho : Mo₁ ≤ Mo₂) (ho2 : Mo₂ ≤ 2 ^ no) :
    (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
        if b.1 < Mb₁ ∧ o.1 < Mo₁ then bornProb nb no (shiftVal L) b o else 0) ≤
      ∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
        if b.1 < Mb₂ ∧ o.1 < Mo₂ then bornProb nb no (shiftVal L) b o else 0 := by
  have hs := shiftVal_nonint hL1 hL6
  rw [bornProb_rect_sum hs (le_trans hb hb2) (le_trans ho ho2),
    bornProb_rect_sum hs hb2 ho2]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split_ifs
  · exact generalRectMass_mono hb ho _
  · exact generalRectMass_mono ho hb _

/-- Full Born acceptance theorem (`thm:rejection`): every admissible retained rectangle has
`p_A > ½ sinc²(3π/8) > 0.307495`, `𝔼[τ] = 1 / p_A < 3.2521`, monotonicity in the cutoffs,
`p_A ≥ ½` when one register retains all states, and `p_A = 1` when both retain all states. -/
theorem bornProb_accept_ge_floor {nb no L Mb Mo : ℕ}
    (hadm : Admissible nb no L) (hMb1 : mmin nb ≤ Mb) (hMb2 : Mb ≤ 2 ^ nb)
    (hMo1 : mmin no ≤ Mo) (hMo2 : Mo ≤ 2 ^ no) :
    let pA : ℝ := ∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
      if b.1 < Mb ∧ o.1 < Mo then bornProb nb no (shiftVal L) b o else 0
    (307495 / 1000000 : ℝ) < (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 ∧
      (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 < pA ∧
      1 / pA < (32521 / 10000 : ℝ) ∧
      ((Mb = 2 ^ nb ∨ Mo = 2 ^ no) → (1 / 2 : ℝ) ≤ pA) ∧
      ((Mb = 2 ^ nb ∧ Mo = 2 ^ no) → pA = 1) := by
  intro pA
  rcases hadm with ⟨hnb1, _, hno1, _, _, hL1, hL6⟩
  have hs := shiftVal_nonint hL1 hL6
  have hspos : 0 < shiftVal L := by
    unfold shiftVal shiftNum shiftDen
    positivity
  have hsle : shiftVal L ≤ (3 : ℝ) / 8 := by
    unfold shiftVal shiftNum shiftDen
    norm_num
    linarith [show (L : ℝ) ≤ 6 by exact_mod_cast hL6]
  have hsinc := acceptance_gt_sinc_floor (max nb no) (min nb no) (shiftVal L)
    min_le_max (by omega) hspos hsle
  have hmnb : mmin nb ≤ 2 ^ nb := by
    unfold mmin
    have h1 : 1 ≤ 2 ^ (nb - 1) := Nat.two_pow_pos _
    have h2 : 2 ^ nb = 2 * 2 ^ (nb - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show nb - 1 + 1 = nb by omega]
    omega
  have hmno : mmin no ≤ 2 ^ no := by
    unfold mmin
    have h1 : 1 ≤ 2 ^ (no - 1) := Nat.two_pow_pos _
    have h2 : 2 ^ no = 2 * 2 ^ (no - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show no - 1 + 1 = no by omega]
    omega
  have hmono : pairAcceptProb nb no L ≤ pA := by
    rw [← bornProb_mmin_eq_pairAcceptProb hnb1 hno1 hL1 hL6]
    exact bornProb_rect_mono hL1 hL6 hMb1 hMb2 hMo1 hMo2
  have hsincLt : (1 / 2 : ℝ) * (Real.sinc (Real.pi * (3 / 8))) ^ 2 < pA :=
    lt_of_lt_of_le (by simpa [pairAcceptProb] using hsinc) hmono
  have hnumLt : (307495 / 1000000 : ℝ) < pA := lt_trans floor_lt_sinc_half hsincLt
  have hrec : 1 / pA < (32521 / 10000 : ℝ) :=
    lt_trans (one_div_lt_one_div_of_lt (by norm_num) hnumLt) (by norm_num)
  refine ⟨floor_lt_sinc_half, hsincLt, hrec, ?_, ?_⟩
  · intro hfull
    dsimp only [pA]
    rw [bornProb_rect_sum hs hMb2 hMo2]
    by_cases h : no ≤ nb
    · simp only [h, ↓reduceIte]
      have hhalf : Mb = 2 ^ max nb no ∨ Mo = 2 ^ min nb no := by
        rwa [max_eq_left h, min_eq_right h]
      refine generalRectMass_full_half_le min_le_max ?_ ?_ ?_ ?_ hhalf hs ?_ ?_
      · rwa [max_eq_left h]
      · rwa [min_eq_right h]
      · rw [max_eq_left h]; unfold mmin at hMb1; omega
      · rw [min_eq_right h]; unfold mmin at hMo1; omega
      · omega
      · omega
    · simp only [h, ↓reduceIte]
      have hlt : nb ≤ no := le_of_not_ge h
      have hhalf : Mo = 2 ^ max nb no ∨ Mb = 2 ^ min nb no := by
        rw [max_eq_right hlt, min_eq_left hlt]
        exact hfull.symm
      refine generalRectMass_full_half_le min_le_max ?_ ?_ ?_ ?_ hhalf hs ?_ ?_
      · rwa [max_eq_right hlt]
      · rwa [min_eq_left hlt]
      · rw [max_eq_right hlt]; unfold mmin at hMo1; omega
      · rw [min_eq_left hlt]; unfold mmin at hMb1; omega
      · omega
      · omega
  · rintro ⟨rfl, rfl⟩
    dsimp only [pA]
    rw [bornProb_rect_sum hs (le_refl _) (le_refl _)]
    by_cases h : no ≤ nb
    · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h]
      exact generalRectMass_full_eq_one h hs
    · have hlt : nb ≤ no := le_of_not_ge h
      simp only [h, ↓reduceIte, max_eq_right hlt, min_eq_left hlt]
      exact generalRectMass_full_eq_one hlt hs

end

end BotgeLean
