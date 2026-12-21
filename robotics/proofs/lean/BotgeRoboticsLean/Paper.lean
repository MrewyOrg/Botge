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
public import BotgeRoboticsLean.QuantumEnvelope

/-!
# Paper interface

Canonical theorem names, one per labeled environment of `botge-robotics.tex`.
-/

namespace BotgeRoboticsLean.Paper

@[expose] public section

theorem def_compose_layout : patterns.length = 30 :=
  patterns_card

theorem thm_layout_separation :
    (∀ pat ∈ patterns,
      colsMonotone (assign pat) ∧
        colsSeparated (computeLayout pat) ∧
        overlaySteps (assign pat)) ∧
      colSpacing > tileW ∧
      |layerStepY| > tileDepthOv :=
  _root_.BotgeRoboticsLean.thm_layout_separation

theorem thm_workspace_reachability :
    ∀ pat ∈ patterns,
      (∀ p ∈ computeLayout pat, inAnnulus p) ∧
        ∀ i ∈ ([0, 1, 2, 3] : List ℕ),
          inAnnulus (bagPoint i placeZ) ∧ inAnnulus (bagPoint i clearZ) :=
  _root_.BotgeRoboticsLean.thm_workspace_reachability

theorem def_fk_ik_5r (q0 q1 q2 : ℝ) :
    q1 + q2 + -(q1 + q2) = 0 ∧ q0 + -q0 = 0 :=
  wrist_identity q0 q1 q2

theorem thm_ik_soundness {x y z : ℝ}
    (hr : 0 < x ^ 2 + y ^ 2)
    (hlo : (rhoMin : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 + (z - (zTildeShift : ℝ)) ^ 2)
    (hhi : x ^ 2 + y ^ 2 + (z - (zTildeShift : ℝ)) ^ 2 ≤ (rhoMax : ℝ) ^ 2) :
    fk5R (ik5R x y z).1 (ik5R x y z).2.1 (ik5R x y z).2.2.1
        (ik5R x y z).2.2.2.1 (ik5R x y z).2.2.2.2 = (x, y, z) ∧
      (ik5R x y z).2.1 + (ik5R x y z).2.2.1 + (ik5R x y z).2.2.2.1 = 0 ∧
      (ik5R x y z).1 + (ik5R x y z).2.2.2.2 = 0 :=
  _root_.BotgeRoboticsLean.thm_ik_soundness hr hlo hhi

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

theorem thm_lyapunov_stability (q2 v1 v2 e1 e2 : ℝ) :
    0 ≤ lyapunovV q2 v1 v2 e1 e2 ∧
      (lyapunovV q2 v1 v2 e1 e2 = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ e1 = 0 ∧ e2 = 0) ∧
      v1 * (-(kp1 * e1 + kd1 * v1)) + v2 * (-(kp2 * e2 + kd2 * v2)) +
          (kp1 * e1 * v1 + kp2 * e2 * v2) =
        -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ∧
      -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ≤ 0 :=
  _root_.BotgeRoboticsLean.thm_lyapunov_stability q2 v1 v2 e1 e2

theorem thm_quintic_clearance {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    quinticDeriv τ ≤ quinticDsMax ∧ clearZ - tileH / 2 - bagRimZ = rimClearanceMin :=
  ⟨(thm_quintic_bounds h0 h1).2.2.2, thm_lipschitz_clearance.1⟩

theorem prop_robotics_certificate :
    (lambdaNum : ℚ) / lambdaDen = lambdaMinLower ∧
      (sinQ2Num : ℚ) / sinQ2Den = (sqrt455Lo : ℚ) / (48 * 2 ^ 80) ∧
      (jacNum : ℚ) / jacDen = (27 : ℚ) * sqrt455Lo / (40000 * 2 ^ 80) ∧
      sqrt455Lo ^ 2 ≤ 455 * (2 ^ 80) ^ 2 ∧
      455 * (2 ^ 80) ^ 2 < (sqrt455Lo + 1) ^ 2 :=
  ⟨lambda_fraction, sin_fraction, jac_fraction, sqrt455_enclosure.1, sqrt455_enclosure.2⟩

theorem thm_nudged_envelope :
    colSpacing - 2 * maxColumnNudge > tileW ∧
      (∀ pat ∈ patterns, ∀ p ∈ computeLayout pat,
        ∀ dx : ℝ, |dx| ≤ (maxColumnNudge : ℝ) →
          (reachMin : ℝ) ^ 2 ≤ ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 ∧
            ((rhoMin : ℝ) ^ 2 ≤
                ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ∧
              ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((placeZ : ℝ) - zTildeShift) ^ 2 ≤
                (rhoMax : ℝ) ^ 2) ∧
            ((rhoMin : ℝ) ^ 2 ≤
                ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ∧
              ((p.1 : ℝ) + dx) ^ 2 + (p.2.1 : ℝ) ^ 2 + ((clearZ : ℝ) - zTildeShift) ^ 2 ≤
                (rhoMax : ℝ) ^ 2)) ∧
      (∀ q2 v1 v2 : ℝ, |v1| ≤ (maxParkKick : ℝ) → |v2| ≤ (maxParkKick : ℝ) →
        lyapunovV q2 v1 v2 0 0 ≤ (139 / 1600 : ℝ) ∧
          -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) ≤ 0) :=
  _root_.BotgeRoboticsLean.thm_nudged_envelope

theorem thm_legal_pick_orders :
    (∀ pat ∈ patterns, ∀ perm : List (ℚ × ℚ × ℚ), perm.Perm (computeLayout pat) →
      (∀ p ∈ perm, inAnnulus p) ∧
        ∀ i ∈ ([0, 1, 2, 3] : List ℕ),
          inAnnulus (bagPoint i placeZ) ∧ inAnnulus (bagPoint i clearZ)) ∧
      clearZ - tileH / 2 - bagRimZ = rimClearanceMin :=
  _root_.BotgeRoboticsLean.thm_legal_pick_orders

end

end BotgeRoboticsLean.Paper
