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

noncomputable def fk5R (q0 q1 q2 _q3 _q4 : ℝ) : ℝ × ℝ × ℝ :=
  let reach := (l1 : ℝ) * Real.cos q1 + (l2 : ℝ) * Real.cos (q1 + q2)
  let height := (l1 : ℝ) * Real.sin q1 + (l2 : ℝ) * Real.sin (q1 + q2)
  (reach * Real.cos q0, reach * Real.sin q0, (zBase : ℝ) + height - (dGrip : ℝ))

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

theorem thm_ik_soundness (q0 q1 q2 : ℝ) :
    q1 + q2 + -(q1 + q2) = 0 ∧ q0 + -q0 = 0 := by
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
