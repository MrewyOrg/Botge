/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Defs

/-!
# Certified compose-arm constants

Exact rational parameters shared by the layout, the 5-DOF kinematics, and the pitch dynamics.
-/

namespace BotgeRoboticsLean

@[expose] public section

/-- Fewest emotes accepted in one rollout. -/
def minEmotes : ℕ := 1
/-- Most emotes accepted in one rollout. -/
def maxEmotes : ℕ := 4
/-- Shoulder height above the stage origin. -/
def zBase : ℚ := 1 / 5
/-- Proximal pitch-link length. -/
def l1 : ℚ := 9 / 20
/-- Distal pitch-link length. -/
def l2 : ℚ := 2 / 5
/-- Gripper offset below the wrist. -/
def dGrip : ℚ := 3 / 50
/-- Inner radius of the reachable annulus. -/
def rhoMin : ℚ := 1 / 5
/-- Outer radius of the reachable annulus. -/
def rhoMax : ℚ := 4 / 5
/-- Tile width used for the column-gap comparison. -/
def tileW : ℚ := 1 / 10
/-- Tile height used for the rim-clearance comparison. -/
def tileH : ℚ := 1 / 10
/-- Thickness of a base tile. -/
def tileDepthBase : ℚ := 3 / 100
/-- Thickness of an overlay tile. -/
def tileDepthOv : ℚ := 1 / 100
/-- Horizontal pitch between adjacent columns. -/
def colSpacing : ℚ := 13 / 100
/-- Signed vertical step between consecutive overlays. -/
def layerStepY : ℚ := -11 / 500
/-- Stage-rail `y` of layer 0. -/
def stageY : ℚ := -21 / 50
/-- Height of the stage rail. -/
def railTopZ : ℚ := 1 / 50
/-- Placement height of a tile center. -/
def placeZ : ℚ := 7 / 100
/-- Bag-grid center `x`. -/
def bagX : ℚ := -2 / 5
/-- Bag-grid center `y`. -/
def bagY : ℚ := -1 / 10
/-- Half-width of one bag cell. -/
def bagHalfX : ℚ := 13 / 200
/-- Half-depth of one bag cell. -/
def bagHalfY : ℚ := 11 / 200
/-- Height of the bag rim. -/
def bagRimZ : ℚ := 7 / 50
/-- Transit height above the bag. -/
def clearZ : ℚ := 9 / 25
/-- Mass of the proximal pitch link. -/
def m1 : ℚ := 4 / 5
/-- Center-of-mass distance of the proximal link. -/
def c1 : ℚ := 9 / 40
/-- Proximal-link inertia about its center of mass. -/
def i1Com : ℚ := 27 / 2000
/-- Mass of the distal pitch link. -/
def m2 : ℚ := 3 / 5
/-- Center-of-mass distance of the distal link. -/
def c2Mass : ℚ := 1 / 5
/-- Distal-link inertia about its center of mass. -/
def i2Com : ℚ := 1 / 125
/-- Constant term of the pitch inertia `M₁₁`. -/
def alpha : ℚ := 83 / 400
/-- Constant term of the pitch inertia `M₁₂` and `M₂₂`. -/
def beta : ℚ := 4 / 125
/-- Coefficient of `cos q₂` in the pitch inertia. -/
def gamma : ℚ := 27 / 500
/-- Gravitational acceleration. -/
def gravity : ℚ := 981 / 100
/-- Proportional gain on the proximal pitch error. -/
def kp1 : ℚ := 120
/-- Proportional gain on the distal pitch error. -/
def kp2 : ℚ := 90
/-- Derivative gain on the proximal pitch rate. -/
def kd1 : ℚ := 24
/-- Derivative gain on the distal pitch rate. -/
def kd2 : ℚ := 18
/-- Minimum horizontal radius of a certified point. -/
def reachMin : ℚ := 9 / 50
/-- Lower endpoint of the certified `cos q₂` interval. -/
def c2Lo : ℚ := -43 / 48
/-- Upper endpoint of the certified `cos q₂` interval. -/
def c2Hi : ℚ := 37 / 48
/-- Certified lower bound on `det M`. -/
def detMMin : ℚ := 27 / 10000
/-- Certified upper bound on `tr M`. -/
def traceMMax : ℚ := 139 / 400
/-- Certified lower bound on `λ_min(M)`. -/
def lambdaMinLower : ℚ := 27 / 3475
/-- Maximum slope of the quintic blend on `[0, 1]`. -/
def quinticDsMax : ℚ := 15 / 8
/-- Certified clearance between the transit and the bag rim. -/
def rimClearanceMin : ℚ := 17 / 100
/-- Maximum certified horizontal column displacement. -/
def maxColumnNudge : ℚ := 1 / 100
/-- Maximum certified pitch velocity impulse magnitude at regulation entry. -/
def maxParkKick : ℚ := 1 / 2
/-- Vertical shift `z_b - d` used by the pitch plane. -/
def zTildeShift : ℚ := 7 / 50

theorem nudge_col_gap : colSpacing - 2 * maxColumnNudge > tileW := by
  unfold colSpacing maxColumnNudge tileW
  norm_num

theorem col_gap : colSpacing > tileW := by
  unfold colSpacing tileW
  norm_num

theorem overlay_gap : -layerStepY > tileDepthOv := by
  unfold layerStepY tileDepthOv
  norm_num

theorem c2_bounds_strict : c2Lo > -1 ∧ c2Hi < 1 := by
  unfold c2Lo c2Hi
  norm_num

theorem clearance_identity :
    clearZ - tileH / 2 - bagRimZ = rimClearanceMin := by
  unfold clearZ tileH bagRimZ rimClearanceMin
  norm_num

theorem lambda_from_bounds :
    detMMin / traceMMax = lambdaMinLower := by
  unfold detMMin traceMMax lambdaMinLower
  norm_num

end

end BotgeRoboticsLean
