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

/-- Column index, layer index, and overlay flag of one assigned slot. -/
abbrev RawSlot := ℤ × ℤ × Bool

/-- Every Boolean word of length `n`. -/
def ofLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (ofLen n).flatMap fun xs => [xs ++ [false], xs ++ [true]]

/-- The thirty overlay patterns of length 1 through 4. -/
def patterns : List (List Bool) :=
  ofLen 1 ++ ofLen 2 ++ ofLen 3 ++ ofLen 4

/-- Assign columns and layers, starting from column `-1`. -/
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

/-- One more than the last column index, or zero when nothing was assigned. -/
def numCols (slots : List RawSlot) : ℤ :=
  match slots.getLast? with
  | some (col, _, _) => col + 1
  | none => 0

theorem patterns_card : patterns.length = 30 := by
  decide

/-- Stage coordinates `(x, y, z)` of an assigned pattern. -/
def computeLayout (overlays : List Bool) : List (ℚ × ℚ × ℚ) :=
  let slots := assign overlays
  let n := numCols slots
  slots.map fun s =>
    let col := s.1
    let layer := s.2.1
    (((col : ℚ) - ((n : ℚ) - 1) / 2) * colSpacing,
      stageY + layerStepY * (layer : ℚ), placeZ)

/-- Column indices never decrease along an assignment. -/
def colsMonotone : List RawSlot → Prop
  | [] | [_] => True
  | a :: b :: rest => a.1 ≤ b.1 ∧ colsMonotone (b :: rest)

/-- Stage `x` values agree or differ by at least one column pitch. -/
def colsSeparated (pts : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ p ∈ pts, ∀ q ∈ pts, p.1 = q.1 ∨ colSpacing ≤ |p.1 - q.1|

/-- Consecutive slots in one column differ in `y` by exactly `layerStepY`. -/
def overlaySteps : List RawSlot → Prop
  | [] | [_] => True
  | a :: b :: rest =>
      (a.1 = b.1 →
        (stageY + layerStepY * (b.2.1 : ℚ)) -
            (stageY + layerStepY * (a.2.1 : ℚ)) = layerStepY) ∧
      overlaySteps (b :: rest)

/-- Bag-grid point `i` at height `z`. -/
def bagPoint (i : ℕ) (z : ℚ) : ℚ × ℚ × ℚ :=
  let sx : ℚ := if i % 2 = 0 then 1 else -1
  let sy : ℚ := if i < 2 then -1 else 1
  (bagX + sx * bagHalfX, bagY + sy * bagHalfY, z)

/-- Horizontal radius and annular reach of one point. -/
def inAnnulus (p : ℚ × ℚ × ℚ) : Prop :=
  reachMin ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 ∧
    rhoMin ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - zTildeShift) ^ 2 ∧
    p.1 ^ 2 + p.2.1 ^ 2 + (p.2.2 - zTildeShift) ^ 2 ≤ rhoMax ^ 2

/-- Decision procedure for monotone column indices. -/
def colsMonotoneDec : (slots : List RawSlot) → Decidable (colsMonotone slots)
  | [] | [_] => isTrue trivial
  | a :: b :: rest =>
    match inferInstanceAs (Decidable (a.1 ≤ b.1)), colsMonotoneDec (b :: rest) with
    | isTrue hle, isTrue hrest => isTrue ⟨hle, hrest⟩
    | isFalse hle, _ => isFalse fun h => hle h.1
    | _, isFalse hrest => isFalse fun h => hrest h.2

instance (slots : List RawSlot) : Decidable (colsMonotone slots) :=
  colsMonotoneDec slots

/-- Decision procedure for consecutive overlay steps. -/
def overlayStepsDec : (slots : List RawSlot) → Decidable (overlaySteps slots)
  | [] | [_] => isTrue trivial
  | a :: b :: rest =>
    let step :=
      (stageY + layerStepY * (b.2.1 : ℚ)) - (stageY + layerStepY * (a.2.1 : ℚ)) = layerStepY
    match inferInstanceAs (Decidable (a.1 = b.1 → step)), overlayStepsDec (b :: rest) with
    | isTrue hstep, isTrue hrest => isTrue ⟨hstep, hrest⟩
    | isFalse hstep, _ => isFalse fun h => hstep h.1
    | _, isFalse hrest => isFalse fun h => hrest h.2

instance (slots : List RawSlot) : Decidable (overlaySteps slots) :=
  overlayStepsDec slots

instance (pts : List (ℚ × ℚ × ℚ)) : Decidable (colsSeparated pts) := by
  unfold colsSeparated
  infer_instance

instance (p : ℚ × ℚ × ℚ) : Decidable (inAnnulus p) := by
  unfold inAnnulus
  infer_instance

lemma patterns_explicit : patterns = [
    [false], [true], [false, false], [false, true], [true, false], [true, true],
    [false, false, false], [false, false, true], [false, true, false], [false, true, true],
    [true, false, false], [true, false, true], [true, true, false], [true, true, true],
    [false, false, false, false], [false, false, false, true], [false, false, true, false],
    [false, false, true, true], [false, true, false, false], [false, true, false, true],
    [false, true, true, false], [false, true, true, true], [true, false, false, false],
    [true, false, false, true], [true, false, true, false], [true, false, true, true],
    [true, true, false, false], [true, true, false, true], [true, true, true, false],
    [true, true, true, true]] := by
  decide

theorem thm_layout_separation :
    (∀ pat ∈ patterns,
      colsMonotone (assign pat) ∧
        colsSeparated (computeLayout pat) ∧
        overlaySteps (assign pat)) ∧
      colSpacing > tileW ∧
      |layerStepY| > tileDepthOv := by
  refine ⟨?_, col_gap, ?_⟩
  · intro pat hpat
    rw [patterns_explicit] at hpat
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals
      first
        | simp [colsMonotone, colsSeparated, overlaySteps, assign, computeLayout, numCols,
          colSpacing, stageY, layerStepY]; norm_num
        | simp [colsMonotone, colsSeparated, overlaySteps, assign, computeLayout, numCols,
          colSpacing, stageY, layerStepY]
  · rw [abs_of_neg (by unfold layerStepY; norm_num)]
    exact overlay_gap

theorem thm_workspace_reachability :
    ∀ pat ∈ patterns,
      (∀ p ∈ computeLayout pat, inAnnulus p) ∧
        ∀ i ∈ ([0, 1, 2, 3] : List ℕ),
          inAnnulus (bagPoint i placeZ) ∧ inAnnulus (bagPoint i clearZ) := by
  intro pat hpat
  refine ⟨?_, ?_⟩
  · rw [patterns_explicit] at hpat
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals
      simp [inAnnulus, computeLayout, assign, numCols, reachMin, rhoMin, rhoMax, zTildeShift,
        placeZ, colSpacing, stageY, layerStepY]; norm_num
  · intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals
      simp [inAnnulus, bagPoint, placeZ, clearZ, bagX, bagY, bagHalfX, bagHalfY, reachMin, rhoMin,
        rhoMax, zTildeShift]; norm_num

end

end BotgeRoboticsLean
