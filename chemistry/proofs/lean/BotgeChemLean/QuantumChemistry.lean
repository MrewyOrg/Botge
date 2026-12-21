/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

/-!
# 5-qubit Grover coverage over the 32-substrate organic atlas (`thm:chem-grover-coverage`)

Proves directly in the Lean kernel that every substrate `i : Fin 32` has between `1` and `12`
compatible reaction partners under `auto` (guaranteeing strict Grover-5 amplification with
first-shot hit probability `≥ 63/100`), that all four explicit condition bitmasks are pairwise
disjoint on every row (no multi-condition collisions), and that `auto` compatibility is symmetric.
-/

namespace BotgeChemLean

@[expose] public section

/-- 32-bit compatibility rows for thermal activation (`heat`). -/
def compatHeat : Fin 32 → ℕ
  | 0 | 1 | 2 | 3 => 0x000000f0
  | 4 | 5 | 6 | 7 => 0x0000000f
  | _ => 0

/-- 32-bit compatibility rows for acid catalysis (`acid`). -/
def compatAcid : Fin 32 → ℕ
  | 7 | 18 | 19 | 20 | 21 | 30 => 0x0001c000
  | 8 | 9 | 10 => 0x00003800
  | 11 | 12 | 13 => 0x00000700
  | 14 | 15 | 16 => 0x403c0080
  | _ => 0

/-- 32-bit compatibility rows for basic activation (`base`). -/
def compatBase : Fin 32 → ℕ
  | 5 | 6 => 0xc0000000
  | 7 => 0xc01c0000
  | 11 | 12 | 13 => 0x03000000
  | 14 | 15 | 16 | 17 => 0x00c00000
  | 18 | 19 => 0xc03c0080
  | 20 => 0xc02c0080
  | 21 => 0x001c0000
  | 22 | 23 => 0x0003c000
  | 24 | 25 => 0x00003800
  | 30 | 31 => 0x001c00e0
  | _ => 0

/-- 32-bit compatibility rows for palladium cross-coupling (`palladium`). -/
def compatPalladium : Fin 32 → ℕ
  | 26 | 27 => 0x30000000
  | 28 | 29 => 0x0c000000
  | _ => 0

/-- Combined 32-bit compatibility row under `auto`. -/
def compatAuto (i : Fin 32) : ℕ :=
  compatHeat i ||| compatAcid i ||| compatBase i ||| compatPalladium i

/-- Exact population count of the lowest 32 bits of `m`. -/
def popcount32 (m : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

/-- Whether row `i` has pairwise disjoint explicit condition bitmasks. -/
def rowDisjoint (i : Fin 32) : Bool :=
  (compatHeat i &&& compatAcid i == 0) &&
  (compatHeat i &&& compatBase i == 0) &&
  (compatHeat i &&& compatPalladium i == 0) &&
  (compatAcid i &&& compatBase i == 0) &&
  (compatAcid i &&& compatPalladium i == 0) &&
  (compatBase i &&& compatPalladium i == 0)

/-- Whether `auto` compatibility holds between substrates `a` and `b`. -/
def autoBit (a b : Fin 32) : Bool :=
  ((compatAuto a >>> b.1) &&& 1) == 1

/-- Boolean check of the full 32-substrate Grover-5 coverage invariant. -/
def allRowsCovered : Bool :=
  (List.finRange 32).all fun i =>
    let p := popcount32 (compatAuto i)
    (1 ≤ p) && (p ≤ 12) && rowDisjoint i

/-- Boolean check that `autoBit` is symmetric on all `32 × 32` ordered pairs. -/
def autoSymmetric : Bool :=
  (List.finRange 32).all fun a =>
    (List.finRange 32).all fun b =>
      autoBit a b == autoBit b a

/-- Sum of `auto` row popcounts matches the certified total `166`. -/
def autoTotal : ℕ :=
  (List.finRange 32).foldl (fun acc i => acc + popcount32 (compatAuto i)) 0

/-- Theorem (`thm:chem-grover-coverage`): every substrate has `1 ≤ popcount ≤ 12` under `auto`,
all four explicit condition masks are pairwise disjoint per row, `auto` is symmetric across all
`32 × 32` pairs, and the active ordered-pair total equals `166`. -/
theorem thm_chem_grover_coverage :
    allRowsCovered = true ∧ autoSymmetric = true ∧ autoTotal = 166 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end

end BotgeChemLean
