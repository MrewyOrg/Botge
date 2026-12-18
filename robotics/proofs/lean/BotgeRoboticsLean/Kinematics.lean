/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Cylindrical 2R forward and inverse kinematics

Half-plane `arctan` replaces `arccos`. The wrist invariants `q3 = -(q1+q2)` and `q4 = -q0`
are part of the inverse map.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- Two-argument arctangent on each open half-plane, with the usual axial values. -/
noncomputable def atan2 (y x : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y / x)
  else if x < 0 then
    if 0 ≤ y then Real.arctan (y / x) + Real.pi
    else Real.arctan (y / x) - Real.pi
  else if 0 < y then Real.pi / 2
  else if y < 0 then -(Real.pi / 2)
  else 0

lemma cos_sin_arctan_pos {x y : ℝ} (hx : 0 < x) :
    Real.cos (Real.arctan (y / x)) * Real.sqrt (x ^ 2 + y ^ 2) = x ∧
      Real.sin (Real.arctan (y / x)) * Real.sqrt (x ^ 2 + y ^ 2) = y := by
  have hrad : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by
    refine Real.sqrt_pos.2 ?_
    nlinarith [sq_nonneg y, sq_pos_of_pos hx]
  have hrewrite : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by
    field_simp [hx.ne']
  constructor
  · rw [Real.cos_arctan, hrewrite]
    rw [Real.sqrt_div (by nlinarith : (0 : ℝ) ≤ x ^ 2 + y ^ 2) (x ^ 2)]
    rw [Real.sqrt_sq hx.le]
    field_simp [hrad.ne', hx.ne']
  · rw [Real.sin_arctan, hrewrite]
    rw [Real.sqrt_div (by nlinarith : (0 : ℝ) ≤ x ^ 2 + y ^ 2) (x ^ 2)]
    rw [Real.sqrt_sq hx.le]
    field_simp [hrad.ne', hx.ne']

lemma cos_sin_atan2 {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    Real.cos (atan2 y x) * Real.sqrt (x ^ 2 + y ^ 2) = x ∧
      Real.sin (atan2 y x) * Real.sqrt (x ^ 2 + y ^ 2) = y := by
  unfold atan2
  split_ifs with hx hneg hy hypos hyneg
  · exact cos_sin_arctan_pos hx
  · have hx' : 0 < -x := neg_pos.mpr hneg
    have hpos := cos_sin_arctan_pos (x := -x) (y := y) hx'
    have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt ((-x) ^ 2 + y ^ 2) := by
      congr 1
      ring
    have hartan : Real.arctan (y / x) = -Real.arctan (y / -x) := by
      have hdiv : y / x = -(y / -x) := by
        field_simp [hneg.ne]
      rw [hdiv, Real.arctan_neg]
    rw [hartan, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg,
      hsqrt]
    simp only [mul_zero, add_zero, sub_zero, neg_mul, mul_neg, neg_neg]
    constructor <;> linarith [hpos.1, hpos.2]
  · have hx' : 0 < -x := neg_pos.mpr hneg
    have hpos := cos_sin_arctan_pos (x := -x) (y := y) hx'
    have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt ((-x) ^ 2 + y ^ 2) := by
      congr 1
      ring
    have hartan : Real.arctan (y / x) = -Real.arctan (y / -x) := by
      have hdiv : y / x = -(y / -x) := by
        field_simp [hneg.ne]
      rw [hdiv, Real.arctan_neg]
    rw [hartan, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg,
      hsqrt]
    simp only [mul_zero, add_zero, sub_zero, neg_mul, mul_neg, neg_neg]
    constructor <;> linarith [hpos.1, hpos.2]
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hneg)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hx0]
    constructor
    · simp
    · rw [show (0 : ℝ) ^ 2 + y ^ 2 = y ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hypos]
      simp
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hneg)
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, hx0]
    constructor
    · simp
    · rw [show (0 : ℝ) ^ 2 + y ^ 2 = y ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg hyneg]
      ring
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hneg)
    have hy0 : y = 0 := le_antisymm (not_lt.mp hypos) (not_lt.mp hyneg)
    exact absurd (by simp [hx0, hy0]) h.ne'

lemma wrist_identity (q0 q1 q2 : ℝ) :
    q1 + q2 + -(q1 + q2) = 0 ∧ q0 + -q0 = 0 := by
  constructor <;> ring

/-- Forward map of the upright cylindrical wrist. `q3` and `q4` do not move the point. -/
noncomputable def fk5R (q0 q1 q2 _q3 _q4 : ℝ) : ℝ × ℝ × ℝ :=
  let reach := (l1 : ℝ) * Real.cos q1 + (l2 : ℝ) * Real.cos (q1 + q2)
  let height := (l1 : ℝ) * Real.sin q1 + (l2 : ℝ) * Real.sin (q1 + q2)
  (reach * Real.cos q0, reach * Real.sin q0, (zBase : ℝ) + height - (dGrip : ℝ))

/-- Elbow-up inverse map, with `q3 = -(q1+q2)` and `q4 = -q0`. -/
noncomputable def ik5R (x y z : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let zt := z - (zTildeShift : ℝ)
  let rho2 := r ^ 2 + zt ^ 2
  let c2 := (rho2 - (l1 : ℝ) ^ 2 - (l2 : ℝ) ^ 2) / (2 * (l1 : ℝ) * (l2 : ℝ))
  let s2 := -Real.sqrt (1 - c2 ^ 2)
  let q0 := atan2 y x
  let q2 := atan2 s2 c2
  let q1 := atan2 zt r - atan2 ((l2 : ℝ) * s2) ((l1 : ℝ) + (l2 : ℝ) * c2)
  (q0, q1, q2, -(q1 + q2), -q0)

theorem thm_ik_soundness {x y z : ℝ}
    (hr : 0 < x ^ 2 + y ^ 2)
    (hlo : (rhoMin : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 + (z - (zTildeShift : ℝ)) ^ 2)
    (hhi : x ^ 2 + y ^ 2 + (z - (zTildeShift : ℝ)) ^ 2 ≤ (rhoMax : ℝ) ^ 2) :
    fk5R (ik5R x y z).1 (ik5R x y z).2.1 (ik5R x y z).2.2.1 (ik5R x y z).2.2.2.1
        (ik5R x y z).2.2.2.2 = (x, y, z) ∧
      (ik5R x y z).2.1 + (ik5R x y z).2.2.1 + (ik5R x y z).2.2.2.1 = 0 ∧
      (ik5R x y z).1 + (ik5R x y z).2.2.2.2 = 0 := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  set zt := z - (zTildeShift : ℝ)
  set rho2 := r ^ 2 + zt ^ 2
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    simpa [r] using Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hrho2 : rho2 = x ^ 2 + y ^ 2 + (z - (zTildeShift : ℝ)) ^ 2 := by
    unfold rho2 zt
    rw [hr2]
  have hrho_lo : (rhoMin : ℝ) ^ 2 ≤ rho2 := by simpa [hrho2] using hlo
  have hrho_hi : rho2 ≤ (rhoMax : ℝ) ^ 2 := by simpa [hrho2] using hhi
  have hrho_pos : (0 : ℝ) < rho2 := lt_of_lt_of_le (by norm_num [rhoMin]) hrho_lo
  have hden : (0 : ℝ) < 2 * (l1 : ℝ) * (l2 : ℝ) := by norm_num [l1, l2]
  set c2 := (rho2 - (l1 : ℝ) ^ 2 - (l2 : ℝ) ^ 2) / (2 * (l1 : ℝ) * (l2 : ℝ))
  have hc2lo :
      (c2Lo : ℝ) =
        ((rhoMin : ℝ) ^ 2 - (l1 : ℝ) ^ 2 - (l2 : ℝ) ^ 2) / (2 * (l1 : ℝ) * (l2 : ℝ)) := by
    norm_num [c2Lo, rhoMin, l1, l2]
  have hc2hi :
      (c2Hi : ℝ) =
        ((rhoMax : ℝ) ^ 2 - (l1 : ℝ) ^ 2 - (l2 : ℝ) ^ 2) / (2 * (l1 : ℝ) * (l2 : ℝ)) := by
    norm_num [c2Hi, rhoMax, l1, l2]
  have hc2_ge : (c2Lo : ℝ) ≤ c2 := by
    rw [hc2lo]
    exact div_le_div_of_nonneg_right (by linarith [hrho_lo]) hden.le
  have hc2_le : c2 ≤ (c2Hi : ℝ) := by
    rw [hc2hi]
    exact div_le_div_of_nonneg_right (by linarith [hrho_hi]) hden.le
  have hc2_sq : c2 ^ 2 < 1 := by
    have hlo_abs : |(c2Lo : ℝ)| = -c2Lo := by
      rw [abs_of_neg]
      norm_num [c2Lo]
    have hhi_abs : |(c2Hi : ℝ)| < |(c2Lo : ℝ)| := by
      norm_num [c2Hi, c2Lo]
    have habs : |c2| ≤ |(c2Lo : ℝ)| := by
      rw [abs_le, hlo_abs]
      constructor
      · linarith [hc2_ge]
      · have : (c2Hi : ℝ) ≤ -c2Lo := by norm_num [c2Hi, c2Lo]
        linarith [hc2_le]
    have hsq : c2 ^ 2 ≤ (c2Lo : ℝ) ^ 2 := (sq_le_sq).2 habs
    have hlo_sq : (c2Lo : ℝ) ^ 2 < 1 := by norm_num [c2Lo]
    linarith
  set s2 := -Real.sqrt (1 - c2 ^ 2)
  have hs2_sq : s2 ^ 2 = 1 - c2 ^ 2 := by
    unfold s2
    rw [neg_sq, Real.sq_sqrt (by linarith [hc2_sq.le])]
  have hcs : c2 ^ 2 + s2 ^ 2 = 1 := by linarith [hs2_sq]
  have hcs_pos : 0 < c2 ^ 2 + s2 ^ 2 := by linarith [hcs]
  set u := (l1 : ℝ) + (l2 : ℝ) * c2
  set v := (l2 : ℝ) * s2
  have huv : u ^ 2 + v ^ 2 = rho2 := by
    have hc2mul : 2 * (l1 : ℝ) * (l2 : ℝ) * c2 =
        rho2 - (l1 : ℝ) ^ 2 - (l2 : ℝ) ^ 2 := by
      unfold c2
      exact mul_div_cancel₀ _ hden.ne'
    unfold u v
    nlinarith [hs2_sq, hc2mul]
  have hu_pos : 0 < u ^ 2 + v ^ 2 := by simpa [huv] using hrho_pos
  have hshift : (zBase : ℝ) - (dGrip : ℝ) = (zTildeShift : ℝ) := by
    norm_num [zBase, dGrip, zTildeShift]
  have hq0 := cos_sin_atan2 (x := x) (y := y) hr
  have halpha := cos_sin_atan2 (x := r) (y := zt) (by simpa [rho2] using hrho_pos)
  have hbeta := cos_sin_atan2 (x := u) (y := v) hu_pos
  have hq2cs := cos_sin_atan2 (x := c2) (y := s2) hcs_pos
  have hrad : Real.sqrt (c2 ^ 2 + s2 ^ 2) = 1 := by rw [hcs, Real.sqrt_one]
  have hcos_q2 : Real.cos (atan2 s2 c2) = c2 := by
    have := hq2cs.1
    rwa [hrad, mul_one] at this
  have hsin_q2 : Real.sin (atan2 s2 c2) = s2 := by
    have := hq2cs.2
    rwa [hrad, mul_one] at this
  have hρ : 0 < Real.sqrt rho2 := Real.sqrt_pos.2 hrho_pos
  have hρsq : Real.sqrt rho2 ^ 2 = rho2 := Real.sq_sqrt hrho_pos.le
  have hcos_a : Real.cos (atan2 zt r) = r / Real.sqrt rho2 := by
    have := halpha.1
    field_simp [hρ.ne'] at this ⊢
    linarith
  have hsin_a : Real.sin (atan2 zt r) = zt / Real.sqrt rho2 := by
    have := halpha.2
    field_simp [hρ.ne'] at this ⊢
    linarith
  have hcos_b : Real.cos (atan2 v u) = u / Real.sqrt rho2 := by
    have := hbeta.1
    field_simp [hρ.ne'] at this ⊢
    rw [← huv]
    linarith
  have hsin_b : Real.sin (atan2 v u) = v / Real.sqrt rho2 := by
    have := hbeta.2
    field_simp [hρ.ne'] at this ⊢
    rw [← huv]
    linarith
  set α := atan2 zt r
  set β := atan2 v u
  set q0 := atan2 y x
  set q2 := atan2 s2 c2
  set q1 := α - β
  have hcos1 : Real.cos q1 = (r * u + zt * v) / rho2 := by
    unfold q1
    rw [Real.cos_sub, hcos_a, hsin_a, hcos_b, hsin_b]
    field_simp [hρ.ne']
    rw [hρsq]
    ring
  have hsin1 : Real.sin q1 = (zt * u - r * v) / rho2 := by
    unfold q1
    rw [Real.sin_sub, hsin_a, hcos_a, hcos_b, hsin_b]
    field_simp [hρ.ne']
    rw [hρsq]
    ring
  have hreach :
      (l1 : ℝ) * Real.cos q1 + (l2 : ℝ) * Real.cos (q1 + q2) = r := by
    rw [Real.cos_add, hcos_q2, hsin_q2]
    have hlin :
        (l1 : ℝ) * Real.cos q1 + (l2 : ℝ) * (Real.cos q1 * c2 - Real.sin q1 * s2) =
          Real.cos q1 * u - Real.sin q1 * v := by
      unfold u v
      ring
    rw [hlin, hcos1, hsin1]
    field_simp [hrho_pos.ne']
    have hgoal :
        u * (r * u + zt * v) - v * (u * zt - r * v) = r * (u ^ 2 + v ^ 2) := by
      ring
    rw [hgoal, huv]
  have hheight :
      (l1 : ℝ) * Real.sin q1 + (l2 : ℝ) * Real.sin (q1 + q2) = zt := by
    rw [Real.sin_add, hcos_q2, hsin_q2]
    have hlin :
        (l1 : ℝ) * Real.sin q1 + (l2 : ℝ) * (Real.sin q1 * c2 + Real.cos q1 * s2) =
          Real.sin q1 * u + Real.cos q1 * v := by
      unfold u v
      ring
    rw [hlin, hsin1, hcos1]
    field_simp [hrho_pos.ne']
    have hgoal :
        u * (zt * u - r * v) + v * (u * r + zt * v) = zt * (u ^ 2 + v ^ 2) := by
      ring
    rw [hgoal, huv]
  have hqdef : ik5R x y z = (q0, q1, q2, -(q1 + q2), -q0) := rfl
  constructor
  · rw [hqdef]
    apply Prod.ext
    · simp only [fk5R, hreach]
      simpa [r, mul_comm] using hq0.1
    · apply Prod.ext
      · simp only [fk5R, hreach]
        simpa [r, mul_comm] using hq0.2
      · simp only [fk5R, hheight]
        unfold zt
        linarith [hshift]
  · rw [hqdef]
    constructor <;> ring

theorem thm_jacobian_nonsingular (r c : ℝ) (hr : (0 : ℝ) < r) (hc : c ^ 2 < 1) :
    0 < r * (l1 : ℝ) * (l2 : ℝ) * Real.sqrt (1 - c ^ 2) := by
  have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hl1 : (0 : ℝ) < l1 := by
    unfold l1
    norm_num
  have hl2 : (0 : ℝ) < l2 := by
    unfold l2
    norm_num
  exact mul_pos (mul_pos (mul_pos hr hl1) hl2) hs

end

end BotgeRoboticsLean
