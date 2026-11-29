/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.BitwiseCorr
public import BotgeLean.Information
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# MSB resonance (Corollary 3.4) and information (`eq:mi-lower`)

At the most significant bits the two omitted kernels share a numerator. The schedule avoids
its zeros by divisibility and bounds the distance from every resonance. The least significant
bits also give a positive information bound at every parametric coupling.
-/

open Finset Function

namespace BotgeLean

@[expose] public section

/-- Most-significant-bit phase `η = u N_min / 4`. -/
noncomputable def msbPhase (n m : ℕ) (u : ℝ) : ℝ :=
  u * (2 : ℝ) ^ min (n + 1) (m + 1) / 4

/-- Most-significant-bit correlation at standard readout, for widths `n+1` and `m+1`. -/
noncomputable def msbCorr (n m : ℕ) (u : ℝ) : ℝ :=
  corr (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u)
    (fun y ↦ spin (y (.inl (Fin.last n)))) (fun y ↦ spin (y (.inr (Fin.last m))))

/-- The factor above the most significant bit is the empty product. -/
theorem bitKernel_last (n : ℕ) (z : ℝ) :
    bitKernel (Fin.last n) z = dirichlet (2 ^ n) z := by
  have h1 (x : ℝ) : dirichlet 1 x = 1 := by simpa using dirichlet_two_pow 0 x
  simp [bitKernel, h1]

private theorem msb_phase_eq (n m : ℕ) (u : ℝ) :
    u / (2 : ℝ) ^ max (n + 1) (m + 1) * 2 ^ (n + m) = msbPhase n m u := by
  have hp : (2 : ℝ) ^ (n + m) * 4 =
      2 ^ max (n + 1) (m + 1) * 2 ^ min (n + 1) (m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  unfold msbPhase
  field_simp
  linear_combination u * hp

private theorem msb_angle_le {k w : ℕ} {u : ℝ} (hu : 0 < u) (hkw : k ≤ w) :
    u * (2 : ℝ) ^ k / (2 * 2 ^ w) ≤ u / 2 := by
  have hpow : (2 : ℝ) ^ k ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hkw
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem msb_den_sin_pos {k w : ℕ} {u : ℝ} (hu : 0 < u) (hupi : u < Real.pi / 2)
    (hkw : k ≤ w) :
    0 < Real.sin (u * (2 : ℝ) ^ k / (2 * 2 ^ w)) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    have := msb_angle_le hu hkw
    linarith [Real.pi_pos])

/-- At standard readout the MSB correlation is the sum of the two terms of `eq:msb-corr`. -/
theorem thm_3_3_msb_corr (n m : ℕ) (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    let η := msbPhase n m u
    msbCorr n m u =
      Real.sin η ^ 2 / (2 ^ (n + 1) * Real.sin (2 * η / 2 ^ (n + 1))) +
        Real.sin η ^ 2 / (2 ^ (m + 1) * Real.sin (2 * η / 2 ^ (m + 1))) := by
  intro η
  let t := u / (2 : ℝ) ^ max (n + 1) (m + 1)
  have he : t * 2 ^ (n + m) = η := msb_phase_eq n m u
  have hB : t * 2 ^ m = 2 * η / 2 ^ (n + 1) := by
    rw [← he, pow_add, pow_succ]
    field_simp
  have hO : t * 2 ^ n = 2 * η / 2 ^ (m + 1) := by
    rw [← he, pow_add, pow_succ]
    field_simp
  have hsB : 0 < Real.sin (2 * η / 2 ^ (n + 1)) := by
    convert msb_den_sin_pos hu hupi (min_le_left (n + 1) (m + 1)) using 2
    unfold η msbPhase
    ring
  have hsO : 0 < Real.sin (2 * η / 2 ^ (m + 1)) := by
    convert msb_den_sin_pos hu hupi (min_le_right (n + 1) (m + 1)) using 2
    unfold η msbPhase
    ring
  unfold msbCorr
  rw [thm_3_3_bitwise_corr, sin_two_mul_neg_pi_div_four]
  change -(-1 / 2) * Real.sin (t * 2 ^ (n + m)) *
    (bitKernel (Fin.last n) (t * 2 ^ m) + bitKernel (Fin.last m) (t * 2 ^ n)) = _
  rw [he, bitKernel_last, bitKernel_last, hB, hO,
    dirichlet_eq_sin_div _ _ hsB.ne', dirichlet_eq_sin_div _ _ hsO.ne']
  push_cast
  have hp (w : ℕ) : (2 : ℝ) ^ w * (2 * η / 2 ^ (w + 1)) = η := by
    rw [pow_succ]
    field_simp
  rw [hp, hp, pow_succ _ n, pow_succ _ m]
  ring

/-- The MSB correlation is positive exactly away from integer multiples of π. -/
theorem thm_3_3_msb_pos_iff (n m : ℕ) (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    0 < msbCorr n m u ↔ ¬∃ k : ℤ, (k : ℝ) * Real.pi = msbPhase n m u := by
  rw [← Real.sin_eq_zero_iff, thm_3_3_msb_corr n m u hu hupi]
  have hs (w : ℕ) (hw : min (n + 1) (m + 1) ≤ w) :
      0 < Real.sin (2 * msbPhase n m u / 2 ^ w) := by
    convert msb_den_sin_pos hu hupi hw using 2
    unfold msbPhase
    ring
  have hb := hs (n + 1) (min_le_left _ _)
  have ho := hs (m + 1) (min_le_right _ _)
  constructor
  · intro h hz
    rw [hz] at h
    norm_num at h
  · intro hz
    positivity

/-- Both MSB denominator sines are positive for every coupling in range. -/
theorem msb_den_pos (n m : ℕ) (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    0 < Real.sin (2 * msbPhase n m u / 2 ^ (n + 1)) ∧
      0 < Real.sin (2 * msbPhase n m u / 2 ^ (m + 1)) := by
  have hs (w : ℕ) (hw : min (n + 1) (m + 1) ≤ w) :
      0 < Real.sin (2 * msbPhase n m u / 2 ^ w) := by
    convert msb_den_sin_pos hu hupi hw using 2
    unfold msbPhase
    ring
  exact ⟨hs (n + 1) (min_le_left _ _), hs (m + 1) (min_le_right _ _)⟩

private theorem schedule_prime_not_dvd (L k : ℕ) (hL : L ≤ 6) :
    ¬19 ∣ (L + 3) * 2 ^ k := by
  have hp : Nat.Prime 19 := by decide
  exact hp.not_dvd_mul (by omega) fun h ↦ (by decide : ¬19 ∣ 2) (hp.dvd_of_dvd_pow h)

/-- The scheduled MSB phase, reduced modulo π, has a numerator between 4 and 72 over 76. -/
private theorem schedule_remainder_bounds (L k : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6)
    (hk : 1 ≤ k) : 4 ≤ ((L + 3) * 2 ^ k) % 76 ∧ ((L + 3) * 2 ^ k) % 76 ≤ 72 := by
  have hn := schedule_prime_not_dvd L k hL6
  rcases k with _ | k
  · omega
  rcases k with _ | k
  · norm_num
    omega
  have h4 : 4 ∣ (L + 3) * 2 ^ (k + 1 + 1) := by
    rw [pow_succ, pow_succ]
    exact ⟨(L + 3) * 2 ^ k, by ring⟩
  have hz : ((L + 3) * 2 ^ (k + 1 + 1)) % 76 ≠ 0 := by
    intro h0
    exact hn ((by decide : 19 ∣ 76).trans (Nat.dvd_of_mod_eq_zero h0))
  omega

private theorem nat_phase_div_mod (L k : ℕ) :
    let a := (L + 3) * 2 ^ k
    uL L * 2 ^ k / 4 = (a / 76 : ℕ) * Real.pi + (a % 76 : ℕ) * Real.pi / 76 := by
  intro a
  have h := Nat.mod_add_div a 76
  have h' := congrArg (fun x : ℕ ↦ (x : ℝ)) h
  push_cast at h'
  unfold uL
  have ha : (a : ℝ) = ((L : ℝ) + 3) * 2 ^ k := by simp [a]
  rw [show ((L : ℝ) + 3) * Real.pi / 19 * 2 ^ k / 4 = ((L : ℝ) + 3) * 2 ^ k * Real.pi / 76 by
    ring, ← ha]
  linear_combination -(Real.pi / 76) * h'

/-- The scheduled phase is at least π/19 away from every integer multiple of π. -/
theorem schedule_msb_distance (L k : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hk : 1 ≤ k) (q : ℤ) :
    Real.pi / 19 ≤ |uL L * 2 ^ k / 4 - q * Real.pi| := by
  set a : ℕ := (L + 3) * 2 ^ k
  obtain ⟨h4, h72⟩ := schedule_remainder_bounds L k hL1 hL6 hk
  have hlo : (4 : ℝ) ≤ (a % 76 : ℕ) := by exact_mod_cast h4
  have hhi : ((a % 76 : ℕ) : ℝ) ≤ 72 := by exact_mod_cast h72
  rw [nat_phase_div_mod L k]
  change Real.pi / 19 ≤ |(a / 76 : ℕ) * Real.pi + (a % 76 : ℕ) * Real.pi / 76 - q * Real.pi|
  by_cases h : q ≤ (a / 76 : ℕ)
  · have hq : (q : ℝ) ≤ (a / 76 : ℕ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr h
    exact le_trans (by nlinarith [Real.pi_pos]) (le_abs_self _)
  · have hq : (a / 76 : ℕ) + (1 : ℝ) ≤ q := by
      have hz := Int.cast_le (R := ℝ) |>.mpr (by omega : ((a / 76 : ℕ) : ℤ) + 1 ≤ q)
      push_cast at hz
      exact hz
    exact le_trans (by nlinarith [Real.pi_pos]) (neg_le_abs _)

/-- The distance bound gives a uniform squared-sine floor. -/
theorem schedule_msb_sin_sq (L k : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) (hk : 1 ≤ k) :
    Real.sin (Real.pi / 19) ^ 2 ≤ Real.sin (uL L * (2 : ℝ) ^ k / 4) ^ 2 := by
  set a : ℕ := (L + 3) * 2 ^ k
  set x : ℝ := (a % 76 : ℕ) * Real.pi / 76
  obtain ⟨h4, h72⟩ := schedule_remainder_bounds L k hL1 hL6 hk
  have hlo : (4 : ℝ) ≤ (a % 76 : ℕ) := by exact_mod_cast h4
  have hhi : ((a % 76 : ℕ) : ℝ) ≤ 72 := by exact_mod_cast h72
  have hx0 : Real.pi / 19 ≤ x := by dsimp [x]; nlinarith [Real.pi_pos]
  have hx1 : x ≤ Real.pi - Real.pi / 19 := by dsimp [x]; nlinarith [Real.pi_pos]
  have hs : Real.sin (Real.pi / 19) ≤ Real.sin x := by
    by_cases h : x ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hx0
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  have hsin0 : 0 ≤ Real.sin (Real.pi / 19) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [nat_phase_div_mod L k]
  change _ ≤ Real.sin ((a / 76 : ℕ) * Real.pi + x) ^ 2
  rw [add_comm, ← Int.cast_natCast (R := ℝ), Real.sin_add_int_mul_pi, mul_pow]
  have h1 : ((-1 : ℝ) ^ ((a / 76 : ℕ) : ℤ)) ^ 2 = 1 := by
    rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h1, one_mul]
  exact pow_le_pow_left₀ hsin0 hs 2

/-- The scheduled MSB correlation is positive at every positive pair of widths. -/
theorem thm_3_3_msb_corr_pos (n m L : ℕ) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    0 < msbCorr n m (uL L) := by
  obtain ⟨hu, hupi⟩ := uL_bounds L hL1 hL6
  rw [thm_3_3_msb_pos_iff n m _ hu hupi]
  rintro ⟨q, hq⟩
  have hd := schedule_msb_distance L (min (n + 1) (m + 1)) hL1 hL6 (by omega) q
  change Real.pi / 19 ≤ |msbPhase n m (uL L) - q * Real.pi| at hd
  rw [← hq, sub_self, abs_zero] at hd
  linarith [Real.pi_pos]

/-- Common-angle dependence of the MSB correlation. -/
theorem thm_3_3_msb_readout (n m : ℕ) (u α : ℝ) :
    corr α (coupling (n + 1) (m + 1) u)
        (fun y ↦ spin (y (.inl (Fin.last n)))) (fun y ↦ spin (y (.inr (Fin.last m)))) =
      -msbCorr n m u * Real.sin (2 * α) := by
  rw [msbCorr, thm_3_3_bitwise_corr, thm_3_3_bitwise_corr, sin_two_mul_neg_pi_div_four]
  ring

/-- For positive MSB correlation, precisely the angles `-π/4 + kπ` attain its maximum. -/
theorem thm_3_3_optimal_rx (c α : ℝ) (hc : 0 < c) :
    -c * Real.sin (2 * α) ≤ c ∧
      (-c * Real.sin (2 * α) = c ↔ ∃ k : ℤ, α = -(Real.pi / 4) + k * Real.pi) := by
  constructor
  · nlinarith [Real.neg_one_le_sin (2 * α)]
  · have he : -c * Real.sin (2 * α) = c ↔ Real.sin (2 * α) = -1 := by
      constructor
      · intro h
        have hz : c * (Real.sin (2 * α) + 1) = 0 := by linarith
        exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hz).resolve_left hc.ne')
      · intro h
        rw [h]
        ring
    rw [he, Real.sin_eq_neg_one_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- The least significant bits are positively correlated for every coupling in range. -/
theorem thm_3_3_lsb_corr_pos (n m : ℕ) (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    0 < corr (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u)
      (fun y ↦ spin (y (.inl 0))) (fun y ↦ spin (y (.inr 0))) := by
  let t := u / (2 : ℝ) ^ max (n + 1) (m + 1)
  have hcos (a : ℕ) (ha : a ≤ max (n + 1) (m + 1)) : 0 < Real.cos (2 ^ a * t) := by
    have ht : 0 < (2 : ℝ) ^ a * t := by positivity
    have hle : (2 : ℝ) ^ a * t ≤ u := by
      unfold t
      rw [mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) hu.le |>.trans_eq
        (mul_comm _ _)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hle.trans_lt hupi⟩
  have hs : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have ht : t ≤ u := div_le_self hu.le (one_le_pow₀ (by norm_num))
    linarith [Real.pi_pos]
  rw [thm_3_3_bitwise_corr, sin_two_mul_neg_pi_div_four, bitKernel_eq_prod, bitKernel_eq_prod]
  simp only [Fin.val_zero, zero_add, pow_zero, mul_one, neg_div, neg_neg]
  change 0 < (1 / 2) * Real.sin t *
    ((∏ k ∈ univ.erase (0 : Fin (n + 1)), Real.cos (2 ^ (k : ℕ) * t)) +
      ∏ k ∈ univ.erase (0 : Fin (m + 1)), Real.cos (2 ^ (k : ℕ) * t))
  have hb : 0 < ∏ k ∈ univ.erase (0 : Fin (n + 1)), Real.cos (2 ^ (k : ℕ) * t) :=
    Finset.prod_pos fun k _ ↦ hcos k (k.isLt.le.trans (le_max_left _ _))
  have ho : 0 < ∏ k ∈ univ.erase (0 : Fin (m + 1)), Real.cos (2 ^ (k : ℕ) * t) :=
    Finset.prod_pos fun k _ ↦ hcos k (k.isLt.le.trans (le_max_right _ _))
  positivity

/-- The joint Born law of the two register values `(B, O)`. -/
noncomputable def jointLaw (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → Fin nb ⊕ Fin no → ℝ)
    (x : (Fin nb → Fin 2) × (Fin no → Fin 2)) : ℝ :=
  born φ J (Sum.elim x.1 x.2)

/-- The most significant bit of an `(n + 1)`-qubit register. -/
def msb (n : ℕ) (x : Fin (n + 1) → Fin 2) : Fin 2 := x (Fin.last n)

private theorem indicator_spin (a b : Fin 2) :
    (if b = a then (1 : ℝ) else 0) = (1 + spin a * spin b) / 2 := by
  fin_cases a <;> fin_cases b <;> norm_num [spin]

/-- Section 3 information: the selected bits have the joint law `(1 ± c) / 4` with
`c = Corr(Z_{b,j}, Z_{o,l})`. -/
theorem thm_3_3_bit_law {nb no : ℕ} (j : Fin nb) (l : Fin no)
    (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (a b : Fin 2) :
    pushPair (fun x ↦ x j) (fun x ↦ x l) (jointLaw nb no φ J) (a, b) =
      (1 + spin a * spin b *
        corr φ J (fun y ↦ spin (y (.inl j))) (fun y ↦ spin (y (.inr l)))) /
        4 := by
  rw [corr_spin]
  have hsum : pushPair (fun x ↦ x j) (fun x ↦ x l) (jointLaw nb no φ J) (a, b) =
      ∑ y, born φ J y * ((1 + spin a * spin (y (.inl j))) / 2 *
        ((1 + spin b * spin (y (.inr l))) / 2)) := by
    rw [pushPair, Finset.sum_filter,
      ← (Equiv.sumArrowEquivProdArrow (Fin nb) (Fin no) (Fin 2)).sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy : jointLaw nb no φ J (Equiv.sumArrowEquivProdArrow _ _ _ y) = born φ J y :=
      congrArg (born φ J) ((Equiv.sumArrowEquivProdArrow _ _ _).symm_apply_apply y)
    rw [hy]
    simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
      Prod.mk.injEq, ← indicator_spin]
    split_ifs <;> simp_all
  have hmean1 := thm_3_3_mean_spin φ J (.inl j)
  have hmean2 := thm_3_3_mean_spin φ J (.inr l)
  have hone := sum_born φ J
  rw [hsum]
  simp only [expect] at hmean1 hmean2 ⊢
  have : ∀ y, born φ J y * ((1 + spin a * spin (y (.inl j))) / 2 *
      ((1 + spin b * spin (y (.inr l))) / 2)) =
      (born φ J y + spin a * (born φ J y * spin (y (.inl j))) +
        spin b * (born φ J y * spin (y (.inr l))) +
        spin a * spin b *
          (born φ J y * (spin (y (.inl j)) * spin (y (.inr l))))) / 4 :=
    fun y ↦ by ring
  simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hmean1, hmean2,
    hone]
  ring

/-- The mutual information of the selected bits is `log 2 - h((1 + c) / 2)` nats. -/
theorem thm_3_3_bit_mutualInfo {nb no : ℕ} (j : Fin nb) (l : Fin no)
    (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ) :
    let c := corr φ J (fun y ↦ spin (y (.inl j))) (fun y ↦ spin (y (.inr l)))
    mutualInfo (pushPair (fun x ↦ x j) (fun x ↦ x l) (jointLaw nb no φ J)) =
      Real.log 2 - Real.binEntropy ((1 + c) / 2) := by
  intro c
  set Q := pushPair (fun x ↦ x j) (fun x ↦ x l) (jointLaw nb no φ J)
  have hQ : ∀ a b, Q (a, b) = (1 + spin a * spin b * c) / 4 := thm_3_3_bit_law j l φ J
  have hmL : ∀ a, margL Q a = 1 / 2 := by
    intro a
    rw [margL, Fin.sum_univ_two, hQ, hQ]
    fin_cases a <;> norm_num [spin] <;> ring
  have hmR : ∀ b, margR Q b = 1 / 2 := by
    intro b
    rw [margR, Fin.sum_univ_two, hQ, hQ]
    fin_cases b <;> norm_num [spin] <;> ring
  have hQ00 : Q (0, 0) = (1 + c) / 4 := by rw [hQ]; norm_num [spin]
  have hQ01 : Q (0, 1) = (1 - c) / 4 := by rw [hQ]; norm_num [spin]; ring
  have hQ10 : Q (1, 0) = (1 - c) / 4 := by rw [hQ]; norm_num [spin]; ring
  have hQ11 : Q (1, 1) = (1 + c) / 4 := by rw [hQ]; norm_num [spin]
  rw [mutualInfo, Fintype.sum_prod_type]
  simp only [hmL, hmR, Fin.sum_univ_two, hQ00, hQ01, hQ10, hQ11]
  set p := (1 + c) / 2 with hp
  have e1 : (1 + c) / 4 / (1 / 2 * (1 / 2)) = 2 * p := by rw [hp]; ring
  have e2 : (1 - c) / 4 / (1 / 2 * (1 / 2)) = 2 * (1 - p) := by rw [hp]; ring
  have e3 : (1 + c) / 4 = p / 2 := by rw [hp]; ring
  have e4 : (1 - c) / 4 = (1 - p) / 2 := by rw [hp]; ring
  rw [e1, e2, e3, e4, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  rcases eq_or_ne p 0 with h0 | h0 <;> rcases eq_or_ne (1 - p) 0 with h1 | h1
  · simp [h0] at h1
  · rw [h0]
    norm_num
    ring
  · have hp1 : p = 1 := by linarith
    rw [hp1]
    norm_num
    ring
  · rw [Real.log_mul two_ne_zero h0, Real.log_mul two_ne_zero h1]
    ring

/-- Specialization of the two-bit law to the most significant bits. -/
theorem thm_3_3_msb_law (n m : ℕ) (φ : ℝ) (J : Fin (n + 1) ⊕ Fin (m + 1) → _ → ℝ)
    (a b : Fin 2) :
    pushPair (msb n) (msb m) (jointLaw (n + 1) (m + 1) φ J) (a, b) =
      (1 + spin a * spin b *
        corr φ J (fun y ↦ spin (y (.inl (Fin.last n)))) (fun y ↦ spin (y (.inr (Fin.last m))))) /
        4 :=
  thm_3_3_bit_law (Fin.last n) (Fin.last m) φ J a b

/-- Section 3 information, `eq:mi-lower`: a cross-register bit pair with correlation `r` gives
`I(B; O) ≥ log 2 - h((1 + r) / 2)` nats, which is positive when `r ≠ 0`. -/
theorem thm_3_3_mi_lower {nb no : ℕ} (j : Fin nb) (l : Fin no) (φ : ℝ)
    (J : Fin nb ⊕ Fin no → Fin nb ⊕ Fin no → ℝ) :
    let r := corr φ J (fun y ↦ spin (y (.inl j))) (fun y ↦ spin (y (.inr l)))
    Real.log 2 - Real.binEntropy ((1 + r) / 2) ≤ mutualInfo (jointLaw nb no φ J) ∧
      (r ≠ 0 → 0 < Real.log 2 - Real.binEntropy ((1 + r) / 2)) := by
  intro r
  refine ⟨?_, fun hr ↦ ?_⟩
  · rw [← thm_3_3_bit_mutualInfo]
    exact mutualInfo_pushPair_le _ _ _ fun x ↦ born_nonneg _ _ _
  · have hne : (1 + r) / 2 ≠ 2⁻¹ := by
      intro h
      exact hr (by linarith)
    exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr hne)

/-- Section 3 information: at standard readout `I(B; O) > 0` for every coupling
`0 < u < π/2`, through the least significant bits, even at an MSB resonance. -/
theorem thm_3_3_mutualInfo_pos (n m : ℕ) (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    0 < mutualInfo (jointLaw (n + 1) (m + 1) (-(Real.pi / 4)) (coupling (n + 1) (m + 1) u)) := by
  obtain ⟨hle, hpos⟩ := thm_3_3_mi_lower (0 : Fin (n + 1)) (0 : Fin (m + 1)) (-(Real.pi / 4))
    (coupling (n + 1) (m + 1) u)
  exact (hpos (thm_3_3_lsb_corr_pos n m u hu hupi).ne').trans_le hle

/-- Section 3 symmetry: joint complement invariance on register values,
`P_L(N_b - 1 - x_b, N_o - 1 - x_o) = P_L(x_b, x_o)`. -/
theorem thm_3_3_jointLaw_compl (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (x : (Fin nb → Fin 2) × (Fin no → Fin 2)) :
    jointLaw nb no φ J (complEquiv _ x.1, complEquiv _ x.2) = jointLaw nb no φ J x ∧
      (finFunctionFinEquiv (complEquiv _ x.1) : ℕ) = 2 ^ nb - 1 - finFunctionFinEquiv x.1 ∧
      (finFunctionFinEquiv (complEquiv _ x.2) : ℕ) = 2 ^ no - 1 - finFunctionFinEquiv x.2 := by
  refine ⟨?_, finFunctionFinEquiv_compl _, finFunctionFinEquiv_compl _⟩
  have h : Sum.elim (complEquiv _ x.1) (complEquiv _ x.2) =
      complEquiv (Fin nb ⊕ Fin no) (Sum.elim x.1 x.2) := by
    funext r
    rcases r with j | l <;> rfl
  rw [jointLaw, jointLaw, h, thm_3_3_born_compl]

/-- Section 3 symmetry: palindromic base marginal `P_B(N_b - 1 - x_b) = P_B(x_b)`. -/
theorem thm_3_3_margL_compl (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (xb : Fin nb → Fin 2) :
    margL (jointLaw nb no φ J) (complEquiv _ xb) = margL (jointLaw nb no φ J) xb := by
  rw [margL, margL, ← (complEquiv (Fin no)).sum_comp]
  exact Finset.sum_congr rfl fun xo _ ↦ (thm_3_3_jointLaw_compl nb no φ J (xb, xo)).1

/-- Section 3 symmetry: palindromic overlay marginal `P_O(N_o - 1 - x_o) = P_O(x_o)`. -/
theorem thm_3_3_margR_compl (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (xo : Fin no → Fin 2) :
    margR (jointLaw nb no φ J) (complEquiv _ xo) = margR (jointLaw nb no φ J) xo := by
  rw [margR, margR, ← (complEquiv (Fin nb)).sum_comp]
  exact Finset.sum_congr rfl fun xb _ ↦ (thm_3_3_jointLaw_compl nb no φ J (xb, xo)).1

private theorem sum_jointLaw_eq_prob (nb no : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin no → _ → ℝ)
    (E : (Fin nb ⊕ Fin no → Fin 2) → Prop) [DecidablePred E] :
    ∑ x with E (Sum.elim x.1 x.2), jointLaw nb no φ J x = prob φ J E := by
  rw [prob, Finset.sum_filter, Finset.sum_filter,
    ← (Equiv.sumArrowEquivProdArrow (Fin nb) (Fin no) (Fin 2)).symm.sum_comp]
  rfl

/-- Section 3 symmetry: the lower half of the base register has probability exactly `1/2`,
`P(B < N_b / 2) = 1/2`. -/
theorem thm_3_3_base_lower_half (n no : ℕ) (φ : ℝ) (J : Fin (n + 1) ⊕ Fin no → _ → ℝ) :
    ∑ x with (finFunctionFinEquiv x.1 : ℕ) < 2 ^ n, jointLaw (n + 1) no φ J x = 1 / 2 := by
  rw [← thm_3_3_uniform_bit φ J (.inl (Fin.last n)),
    ← sum_jointLaw_eq_prob (n + 1) no φ J (fun y ↦ y (.inl (Fin.last n)) = 0)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Sum.elim_inl]
  exact finFunctionFinEquiv_lt_half_iff x.1

/-- Section 3 symmetry: the lower half of the overlay register has probability exactly `1/2`. -/
theorem thm_3_3_overlay_lower_half (nb m : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin (m + 1) → _ → ℝ) :
    ∑ x with (finFunctionFinEquiv x.2 : ℕ) < 2 ^ m, jointLaw nb (m + 1) φ J x = 1 / 2 := by
  rw [← thm_3_3_uniform_bit φ J (.inr (Fin.last m)),
    ← sum_jointLaw_eq_prob nb (m + 1) φ J (fun y ↦ y (.inr (Fin.last m)) = 0)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Sum.elim_inr]
  exact finFunctionFinEquiv_lt_half_iff x.2

/-- Section 3 symmetry: every admissible base domain `M_b ≥ N_b / 2` has `P(B < M_b) ≥ 1/2`. -/
theorem thm_3_3_base_domain_half (n no : ℕ) (φ : ℝ) (J : Fin (n + 1) ⊕ Fin no → _ → ℝ)
    (M : ℕ) (hM : 2 ^ n ≤ M) :
    1 / 2 ≤ ∑ x with (finFunctionFinEquiv x.1 : ℕ) < M, jointLaw (n + 1) no φ J x := by
  rw [← thm_3_3_base_lower_half n no φ J]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun x _ h ↦ lt_of_lt_of_le h hM)
    (fun x _ _ ↦ born_nonneg _ _ _)

/-- Section 3 symmetry: every admissible overlay domain `M_o ≥ N_o / 2` has `P(O < M_o) ≥ 1/2`. -/
theorem thm_3_3_overlay_domain_half (nb m : ℕ) (φ : ℝ) (J : Fin nb ⊕ Fin (m + 1) → _ → ℝ)
    (M : ℕ) (hM : 2 ^ m ≤ M) :
    1 / 2 ≤ ∑ x with (finFunctionFinEquiv x.2 : ℕ) < M, jointLaw nb (m + 1) φ J x := by
  rw [← thm_3_3_overlay_lower_half nb m φ J]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun x _ h ↦ lt_of_lt_of_le h hM)
    (fun x _ _ ↦ born_nonneg _ _ _)

end

end BotgeLean
