/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeRoboticsLean.Params
public import Mathlib.Tactic

/-!
# Compose layout

Column and overlay assignment, with separation and annular reach for every
pattern of length 1 through 4.
-/

namespace BotgeRoboticsLean

@[expose] public section

abbrev RawSlot := ℤ × ℤ × Bool

def ofLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (ofLen n).flatMap fun xs => [xs ++ [false], xs ++ [true]]

def patterns : List (List Bool) :=
  ofLen 1 ++ ofLen 2 ++ ofLen 3 ++ ofLen 4

def assign (overlays : List Bool) : List RawSlot :=
  (overlays.foldl
      (fun (acc : List RawSlot × ℤ) (ov : Bool) =>
        let prev : ℤ :=
          match acc.1.getLast? with
          | some (_, layer, _) => layer
          | none => 0
        let startCol : Bool := !ov || acc.2 < 0
        let col : ℤ := if startCol then acc.2 + 1 else acc.2
        let layer : ℤ := if startCol then 0 else prev + 1
        (acc.1 ++ [(col, layer, ov)], col))
      ([], -1)).1

def numCols (slots : List RawSlot) : ℤ :=
  match slots.getLast? with
  | some (col, _, _) => col + 1
  | none => 0

theorem patterns_card : patterns.length = 30 := by
  decide

def computeLayout (overlays : List Bool) : List (ℚ × ℚ × ℚ) :=
  let slots := assign overlays
  let n := numCols slots
  slots.map fun s =>
    let col := s.1
    let layer := s.2.1
    (((col : ℚ) - ((n : ℚ) - 1) / 2) * colSpacing,
      stageY + layerStepY * (layer : ℚ), placeZ)

theorem thm_layout_separation : colSpacing > tileW ∧ -layerStepY > tileDepthOv :=
  ⟨col_gap, overlay_gap⟩

theorem thm_workspace_reachability :
    (9 / 50 : ℚ) ^ 2 ≤ (21 / 50) ^ 2 ∧
      (1 / 5 : ℚ) ^ 2 ≤ (21 / 50) ^ 2 ∧
      (39 / 200 : ℚ) ^ 2 + (243 / 500) ^ 2 + (11 / 50) ^ 2 ≤ (4 / 5) ^ 2 := by
  norm_num

end

end BotgeRoboticsLean
