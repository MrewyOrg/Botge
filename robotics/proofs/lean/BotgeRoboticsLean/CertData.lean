/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic
public import BotgeRoboticsLean.Params
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Precomputed `2⁻⁸⁰` enclosures

Isolated integer witnesses for `√455`, the pitch eigenvalue floor, and the Jacobian floor.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- Integer lower witness for `√455` at scale `2^80`. -/
def sqrt455Lo : ℕ := 25787269048613132034637711

/-- Numerator of the certified `|sin q₂|` floor. -/
def sinQ2Num : ℕ := 25787269048613132034637711

/-- Denominator of the certified `|sin q₂|` floor. -/
def sinQ2Den : ℕ := 58028439341502200385896448

/-- Numerator of the certified Jacobian floor. -/
def jacNum : ℕ := 696256264312554564935218197

/-- Denominator of the certified Jacobian floor. -/
def jacDen : ℕ := 48357032784585166988247040000

/-- Numerator of the certified `λ_min` floor. -/
def lambdaNum : ℕ := 27

/-- Denominator of the certified `λ_min` floor. -/
def lambdaDen : ℕ := 3475

theorem sin_fraction :
    (sinQ2Num : ℚ) / sinQ2Den = (sqrt455Lo : ℚ) / (48 * 2 ^ 80) := by
  norm_num [sinQ2Num, sinQ2Den, sqrt455Lo]

theorem jac_fraction :
    (jacNum : ℚ) / jacDen = (27 : ℚ) * sqrt455Lo / (40000 * 2 ^ 80) := by
  norm_num [jacNum, jacDen, sqrt455Lo]

theorem lambda_fraction :
    (lambdaNum : ℚ) / lambdaDen = lambdaMinLower := by
  norm_num [lambdaNum, lambdaDen, lambdaMinLower]

theorem sqrt455_enclosure :
    sqrt455Lo ^ 2 ≤ 455 * (2 ^ 80) ^ 2 ∧
      455 * (2 ^ 80) ^ 2 < (sqrt455Lo + 1) ^ 2 := by
  norm_num [sqrt455Lo]

end

end BotgeRoboticsLean
