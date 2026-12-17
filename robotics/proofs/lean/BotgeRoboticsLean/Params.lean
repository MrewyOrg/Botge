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

def minEmotes : ℕ := 1
def maxEmotes : ℕ := 4
def zBase : ℚ := 1 / 5
def l1 : ℚ := 9 / 20
def l2 : ℚ := 2 / 5
def dGrip : ℚ := 3 / 50
def rhoMin : ℚ := 1 / 5
def rhoMax : ℚ := 4 / 5
def tileW : ℚ := 1 / 10
def tileH : ℚ := 1 / 10
def tileDepthBase : ℚ := 3 / 100
def tileDepthOv : ℚ := 1 / 100
def colSpacing : ℚ := 13 / 100
def layerStepY : ℚ := -11 / 500
def stageY : ℚ := -21 / 50
def railTopZ : ℚ := 1 / 50
def placeZ : ℚ := 7 / 100
def bagX : ℚ := -2 / 5
def bagY : ℚ := -1 / 10
def bagHalfX : ℚ := 13 / 200
def bagHalfY : ℚ := 11 / 200
def bagRimZ : ℚ := 7 / 50
def clearZ : ℚ := 9 / 25
def m1 : ℚ := 4 / 5
def c1 : ℚ := 9 / 40
def i1Com : ℚ := 27 / 2000
def m2 : ℚ := 3 / 5
def c2Mass : ℚ := 1 / 5
def i2Com : ℚ := 1 / 125
def alpha : ℚ := 83 / 400
def beta : ℚ := 4 / 125
def gamma : ℚ := 27 / 500
def gravity : ℚ := 981 / 100
def kp1 : ℚ := 120
def kp2 : ℚ := 90
def kd1 : ℚ := 24
def kd2 : ℚ := 18
def reachMin : ℚ := 9 / 50
def c2Lo : ℚ := -43 / 48
def c2Hi : ℚ := 37 / 48
def detMMin : ℚ := 27 / 10000
def traceMMax : ℚ := 139 / 400
def lambdaMinLower : ℚ := 27 / 3475
def quinticDsMax : ℚ := 15 / 8
def rimClearanceMin : ℚ := 17 / 100
def zTildeShift : ℚ := 7 / 50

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
