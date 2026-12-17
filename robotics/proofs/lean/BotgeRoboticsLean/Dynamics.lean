/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Pitch inertia, Coriolis, and passivity
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- `(1, 1)` entry of the pitch inertia. -/
noncomputable def pitchM11 (q2 : ℝ) : ℝ := alpha + 2 * gamma * Real.cos q2

/-- `(1, 2)` entry of the pitch inertia. -/
noncomputable def pitchM12 (q2 : ℝ) : ℝ := beta + gamma * Real.cos q2

/-- `(2, 2)` entry of the pitch inertia. -/
def pitchM22 : ℝ := beta

/-- Determinant of the pitch inertia. -/
noncomputable def pitchDet (q2 : ℝ) : ℝ :=
  pitchM11 q2 * pitchM22 - pitchM12 q2 * pitchM12 q2

/-- Trace of the pitch inertia. -/
noncomputable def pitchTrace (q2 : ℝ) : ℝ := pitchM11 q2 + pitchM22

theorem thm_inertia_spd (q2 : ℝ) :
    pitchDet q2 ≥ (27 / 10000 : ℝ) ∧ pitchTrace q2 ≤ (139 / 400 : ℝ) := by
  have hcos2 : Real.cos q2 ^ 2 ≤ 1 := Real.cos_sq_le_one q2
  have hcos : Real.cos q2 ≤ 1 := Real.cos_le_one q2
  unfold pitchDet pitchTrace pitchM11 pitchM12 pitchM22 alpha beta gamma
  constructor
  · nlinarith [hcos2]
  · nlinarith [hcos]

/-- Coriolis coefficient `h(q₂) = -γ sin q₂`. -/
noncomputable def coriolisH (q2 : ℝ) : ℝ := -gamma * Real.sin q2

theorem thm_coriolis_passivity (h qd1 qd2 : ℝ) :
    2 * h * qd2 - 2 * (h * qd2) = 0 ∧
      h * qd2 - 2 * (h * (qd1 + qd2)) = -(2 * h * qd1 + h * qd2) ∧
      h * qd2 - 2 * (-h * qd1) = 2 * h * qd1 + h * qd2 ∧
      qd1 * ((2 * h * qd2) * qd1 + (h * qd2) * qd2) + qd2 * ((h * qd2) * qd1) =
        2 * (qd1 * ((h * qd2) * qd1 + h * (qd1 + qd2) * qd2) + qd2 * ((-h * qd1) * qd1)) := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end

end BotgeRoboticsLean
