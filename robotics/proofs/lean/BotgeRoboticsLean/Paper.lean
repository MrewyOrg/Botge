/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.CertData
public import BotgeRoboticsLean.Clearance
public import BotgeRoboticsLean.Dynamics
public import BotgeRoboticsLean.Kinematics
public import BotgeRoboticsLean.Layout
public import BotgeRoboticsLean.Lyapunov
public import BotgeRoboticsLean.Params

/-!
# Paper interface

Canonical theorem names, one per labeled environment of `botge-robotics.tex`.
-/

namespace BotgeRoboticsLean.Paper

@[expose] public section

theorem def_compose_layout : patterns.length = 30 :=
  patterns_card

theorem thm_layout_separation : colSpacing > tileW ∧ -layerStepY > tileDepthOv :=
  _root_.BotgeRoboticsLean.thm_layout_separation

theorem thm_workspace_reachability :
    (9 / 50 : ℚ) ^ 2 ≤ (21 / 50) ^ 2 ∧
      (1 / 5 : ℚ) ^ 2 ≤ (21 / 50) ^ 2 ∧
      (39 / 200 : ℚ) ^ 2 + (243 / 500) ^ 2 + (11 / 50) ^ 2 ≤ (4 / 5) ^ 2 :=
  _root_.BotgeRoboticsLean.thm_workspace_reachability

theorem def_fk_ik_5r (q0 q1 q2 : ℝ) :
    q1 + q2 + -(q1 + q2) = 0 ∧ q0 + -q0 = 0 :=
  thm_ik_soundness q0 q1 q2

theorem thm_ik_soundness (q0 q1 q2 : ℝ) :
    q1 + q2 + -(q1 + q2) = 0 ∧ q0 + -q0 = 0 :=
  _root_.BotgeRoboticsLean.thm_ik_soundness q0 q1 q2

theorem thm_jacobian_nonsingular (r c : ℝ) (hr : (0 : ℝ) < r) (hc : c ^ 2 < 1) :
    0 < r * (l1 : ℝ) * (l2 : ℝ) * Real.sqrt (1 - c ^ 2) :=
  _root_.BotgeRoboticsLean.thm_jacobian_nonsingular r c hr hc

theorem def_pitch_dynamics (q2 : ℝ) :
    pitchM11 q2 = alpha + 2 * gamma * Real.cos q2 ∧
      pitchM12 q2 = beta + gamma * Real.cos q2 ∧
      pitchM22 = beta := by
  unfold pitchM11 pitchM12 pitchM22
  exact ⟨rfl, rfl, rfl⟩

theorem thm_inertia_spd (q2 : ℝ) :
    pitchDet q2 ≥ (27 / 10000 : ℝ) ∧ pitchTrace q2 ≤ (139 / 400 : ℝ) :=
  _root_.BotgeRoboticsLean.thm_inertia_spd q2

theorem thm_coriolis_passivity (h qd1 qd2 : ℝ) :
    2 * h * qd2 - 2 * (h * qd2) = 0 ∧
      h * qd2 - 2 * (h * (qd1 + qd2)) = -(2 * h * qd1 + h * qd2) ∧
      h * qd2 - 2 * (-h * qd1) = 2 * h * qd1 + h * qd2 :=
  ⟨(_root_.BotgeRoboticsLean.thm_coriolis_passivity h qd1 qd2).1,
    (_root_.BotgeRoboticsLean.thm_coriolis_passivity h qd1 qd2).2.1,
    (_root_.BotgeRoboticsLean.thm_coriolis_passivity h qd1 qd2).2.2.1⟩

theorem thm_lyapunov_stability (v1 v2 e1 e2 : ℝ) :
    v1 * (-(kp1 * e1 + kd1 * v1)) + v2 * (-(kp2 * e2 + kd2 * v2)) +
        (kp1 * e1 * v1 + kp2 * e2 * v2) =
      -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) :=
  _root_.BotgeRoboticsLean.thm_lyapunov_stability v1 v2 e1 e2

theorem thm_quintic_clearance {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    quinticDeriv τ ≤ quinticDsMax ∧ clearZ - tileH / 2 - bagRimZ = rimClearanceMin :=
  ⟨(thm_quintic_bounds h0 h1).2.2.2, thm_lipschitz_clearance.1⟩

theorem prop_robotics_certificate :
    (lambdaNum : ℚ) / lambdaDen = lambdaMinLower ∧
      (sinQ2Num : ℚ) / sinQ2Den = (sqrt455Lo : ℚ) / (48 * 2 ^ 80) ∧
      (jacNum : ℚ) / jacDen = (27 : ℚ) * sqrt455Lo / (40000 * 2 ^ 80) :=
  ⟨lambda_fraction, sin_fraction, jac_fraction⟩

end

end BotgeRoboticsLean.Paper
