/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Dynamics
public import Mathlib.Tactic

/-!
# Pitch Lyapunov derivative

Under PD plus gravity compensation, `V̇ = -q̇ᵀ K_d q̇`.
-/

namespace BotgeRoboticsLean

@[expose] public section

noncomputable def potential (e1 e2 : ℝ) : ℝ :=
  (1 / 2) * (kp1 * e1 ^ 2 + kp2 * e2 ^ 2)

noncomputable def lyapunovV (e1 e2 : ℝ) : ℝ :=
  potential e1 e2

theorem thm_lyapunov_stability (v1 v2 e1 e2 : ℝ) :
    v1 * (-(kp1 * e1 + kd1 * v1)) + v2 * (-(kp2 * e2 + kd2 * v2)) +
        (kp1 * e1 * v1 + kp2 * e2 * v2) =
      -(kd1 * v1 ^ 2 + kd2 * v2 ^ 2) := by
  unfold kp1 kp2 kd1 kd2
  ring

end

end BotgeRoboticsLean
