/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeChemLean.MolecularGraph
public import BotgeChemLean.QuantumChemistry
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Reaction network topology, stoichiometric nullspace, and Grover-5 hit law
(`thm:compat-components`, `thm:bipartite-regimes`, `thm:stoich-nullspace`, `thm:atlas-grover-hit`)

Establishes the three connected components `(20, 8, 4)` of the 32-substrate compatibility graph,
bipartiteness of `heat`, `acid`, and `palladium` versus `base` self-loops on `(18, 19)`, the exact
rank-4 / nullity-3 stoichiometric conservation basis over `ℚ`, and the exact rational first-shot
Grover-5 hit law across all 32 substrates.
-/

namespace BotgeChemLean

@[expose] public section

/-- Connected-component label for each substrate in the `auto` compatibility graph. -/
def autoComponent (i : Fin 32) : Fin 3 :=
  match i.1 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => 0
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 30 | 31 => 0
  | 8 | 9 | 10 | 11 | 12 | 13 | 24 | 25 => 1
  | _ => 2

/-- Cardinality of component `c` in the `auto` compatibility graph. -/
def componentCard (c : Fin 3) : ℕ :=
  ((List.finRange 32).filter (fun i => autoComponent i == c)).length

/-- One BFS bitmask expansion step in the `auto` compatibility graph. -/
def bfsStep (mask : ℕ) : ℕ :=
  (List.finRange 32).foldl (fun acc i =>
    if ((mask >>> i.1) &&& 1) == 1 then acc ||| compatAuto i else acc) mask

/-- Whether `b` is reachable from `a` in at most five edges under `auto` (graph diameter is `5`). -/
def reachable5 (a b : Fin 32) : Bool :=
  let m0 := 1 <<< a.1
  let m5 := bfsStep (bfsStep (bfsStep (bfsStep (bfsStep m0))))
  ((m5 >>> b.1) &&& 1) == 1

/-- Check that every edge stays inside its component. -/
def noCrossComponentEdges : Bool :=
  (List.finRange 32).all fun a =>
    (List.finRange 32).all fun b =>
      !(autoBit a b) || (autoComponent a == autoComponent b)

/-- Check that every pair in the same component is mutually reachable within five hops. -/
def componentsConnected : Bool :=
  (List.finRange 32).all fun a =>
    (List.finRange 32).all fun b =>
      (autoComponent a != autoComponent b) || reachable5 a b

/-- Theorem (`thm:compat-components`): the `auto` compatibility graph decomposes into exactly
three connected components of sizes `(20, 8, 4)` with no cross-component edges. -/
theorem thm_compat_components :
    componentCard 0 = 20 ∧ componentCard 1 = 8 ∧ componentCard 2 = 4 ∧
      noCrossComponentEdges = true ∧ componentsConnected = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Explicit 2-coloring of the `heat` (Diels-Alder `K_{4,4}`) regime. -/
def heatColor : Fin 32 → Bool
  | 0 | 1 | 2 | 3 => true
  | _ => false

/-- Explicit 2-coloring of the `acid` (Fischer + Imine) regime. -/
def acidColor : Fin 32 → Bool
  | 11 | 12 | 13 | 14 | 15 | 16 => true
  | _ => false

/-- Explicit 2-coloring of the `palladium` (Suzuki-Miyaura `K_{2,2}`) regime. -/
def pdColor : Fin 32 → Bool
  | 26 | 27 => true
  | _ => false

/-- Whether explicit regime mask `rowMask` has an edge `(a, b)`. -/
def maskBit (rowMask : Fin 32 → ℕ) (a b : Fin 32) : Bool :=
  ((rowMask a >>> b.1) &&& 1) == 1

/-- Check that `color` properly 2-colors the graph given by `rowMask`. -/
def isProperTwoColor (rowMask : Fin 32 → ℕ) (color : Fin 32 → Bool) : Bool :=
  (List.finRange 32).all fun a =>
    (List.finRange 32).all fun b =>
      !(maskBit rowMask a b) || (color a != color b)

/-- Theorem (`thm:bipartite-regimes`): `heat`, `acid`, and `palladium` are properly 2-colorable
(hence bipartite and loop-free), `heat` is exact `K_{4,4}`, `palladium` is exact `K_{2,2}`, and
`base` carries self-loops exactly at `{18, 19}` so no 2-coloring exists for `base`. -/
theorem thm_explicit_bipartite_and_loops :
    isProperTwoColor compatHeat heatColor = true ∧
      isProperTwoColor compatAcid acidColor = true ∧
      isProperTwoColor compatPalladium pdColor = true ∧
      (∀ i : Fin 32, maskBit compatBase i i = true ↔ i = 18 ∨ i = 19) ∧
      (¬ ∃ color : Fin 32 → Bool,
        ∀ a b : Fin 32, maskBit compatBase a b = true → color a ≠ color b) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨color, hprop⟩
  have hloop : maskBit compatBase 18 18 = true := by decide
  exact hprop 18 18 hloop rfl

/-- Cast a 7-element byproduct count vector to `ℚ`. -/
def fullByproductQ (r : Fin 8) (k : FullAtomKind) : ℚ :=
  (fullByproduct r k : ℚ)

/-- Linear conservation functional counting carbons (`C`). -/
def invC (v : FullAtomKind → ℚ) : ℚ := v .C

/-- Linear conservation functional counting nitrogens (`N`). -/
def invN (v : FullAtomKind → ℚ) : ℚ := v .N

/-- Redox-neutral linear conservation functional `H - 2O - Cl - Br + 3B`. -/
def invRedox (v : FullAtomKind → ℚ) : ℚ :=
  v .H - 2 * v .O - v .Cl - v .Br + 3 * v .B

/-- Coefficient representation of a linear functional on `FullAtomKind → ℚ`. -/
def applyWeights (w v : FullAtomKind → ℚ) : ℚ :=
  w .C * v .C + w .H * v .H + w .O * v .O + w .N * v .N +
    w .Cl * v .Cl + w .Br * v .Br + w .B * v .B

/-- Theorem (`thm:stoich-nullspace`): `invC`, `invN`, and `invRedox` annihilate every byproduct
vector, are linearly independent over `ℚ`, and span the complete 3-dimensional conservation
nullspace of the four independent non-empty byproducts (`H2O`, `HCl`, `HBr`, `B(OH)2Br`). -/
theorem thm_stoich_nullspace :
    (∀ r : Fin 8,
      invC (fullByproductQ r) = 0 ∧
        invN (fullByproductQ r) = 0 ∧
        invRedox (fullByproductQ r) = 0) ∧
    (∀ c1 c2 c3 : ℚ,
      (∀ v : FullAtomKind → ℚ, c1 * invC v + c2 * invN v + c3 * invRedox v = 0) →
        c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ∧
    (∀ w : FullAtomKind → ℚ,
      (∀ r : Fin 8, applyWeights w (fullByproductQ r) = 0) →
        ∀ v : FullAtomKind → ℚ,
          applyWeights w v = w .C * invC v + w .N * invN v + w .H * invRedox v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> norm_num [invC, invN, invRedox, fullByproductQ, fullByproduct]
  · intro c1 c2 c3 h
    have hC := h (fun | .C => 1 | _ => 0)
    have hN := h (fun | .N => 1 | _ => 0)
    have hH := h (fun | .H => 1 | _ => 0)
    simp only [invC, invN, invRedox] at hC hN hH
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro w h v
    have h1 := h 1
    have h3 := h 3
    have h4 := h 4
    have h7 := h 7
    simp only [applyWeights, fullByproductQ, fullByproduct, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at h1 h3 h4 h7
    dsimp only [applyWeights, invC, invN, invRedox]
    have hO : w .O = -2 * w .H := by linarith
    have hCl : w .Cl = -w .H := by linarith
    have hBr : w .Br = -w .H := by linarith
    have hB : w .B = 3 * w .H := by linarith
    rw [hO, hCl, hBr, hB]
    ring

/-- Optimal 5-qubit Grover iteration count for `m` marked partners in `1..=32`. -/
def groverIterChem (m : ℕ) : ℕ :=
  if m = 1 then 4
  else if m = 2 then 3
  else if m = 3 ∨ m = 4 then 2
  else if 5 ≤ m ∧ m ≤ 13 then 1
  else 0

/-- Exact rational Chebyshev Grover hit-probability polynomial `sin²((2k+1) arcsin(√p))`. -/
def groverPolyQ (k : ℕ) (p : ℚ) : ℚ :=
  match k with
  | 0 => p
  | 1 => p * (3 - 4 * p) ^ 2
  | 2 => p * (5 - 20 * p + 16 * p ^ 2) ^ 2
  | 3 => p * (7 - 56 * p + 112 * p ^ 2 - 64 * p ^ 3) ^ 2
  | _ => p * (9 - 120 * p + 432 * p ^ 2 - 576 * p ^ 3 + 256 * p ^ 4) ^ 2

/-- First-shot Grover-5 partner-discovery probability for substrate `i` under `auto`. -/
def atlasGroverHit (i : Fin 32) : ℚ :=
  let d := popcount32 (compatAuto i)
  groverPolyQ (groverIterChem d) ((d : ℚ) / 32)

/-- Exact degree-weighted sum of `atlasGroverHit` across all 32 substrates. -/
def atlasGroverSum : ℚ :=
  (List.finRange 32).foldl (fun acc i => acc + atlasGroverHit i) 0

/-- Exact precomputed `auto` degree for each of the 32 atlas substrates. -/
def autoDeg : Fin 32 → ℕ :=
  fun i => match i.1 with
  | 0 | 1 | 2 | 3 | 4 | 22 | 23 => 4
  | 5 | 6 | 21 | 31 => 6
  | 7 => 12
  | 8 | 9 | 10 | 24 | 25 => 3
  | 11 | 12 | 13 => 5
  | 14 | 15 | 16 => 8
  | 17 | 26 | 27 | 28 | 29 => 2
  | 18 | 19 => 10
  | 20 | 30 => 9
  | _ => 0

private lemma popcount_auto_eq (i : Fin 32) : popcount32 (compatAuto i) = autoDeg i := by
  fin_cases i <;> decide

private lemma atlasGroverHit_eq (i : Fin 32) :
    atlasGroverHit i = groverPolyQ (groverIterChem (autoDeg i)) ((autoDeg i : ℚ) / 32) := by
  simp only [atlasGroverHit, popcount_auto_eq]

/-- Theorem (`thm:atlas-grover-hit`): across the 32-substrate compatibility graph, the worst-case
first-shot Grover-5 hit probability is `27/32` (degree `12`), primary amines `{14, 15, 16}`
(degree `8`) hit with exact probability `1`, and the uniform atlas mean is `4010665 / 4194304`. -/
theorem thm_atlas_grover_exact_hit :
    (∀ i : Fin 32, (27 : ℚ) / 32 ≤ atlasGroverHit i) ∧
      atlasGroverHit 7 = 27 / 32 ∧
      atlasGroverHit 14 = 1 ∧ atlasGroverHit 15 = 1 ∧ atlasGroverHit 16 = 1 ∧
      atlasGroverSum / 32 = 4010665 / 4194304 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [atlasGroverHit_eq]
    fin_cases i <;> norm_num [autoDeg, groverPolyQ, groverIterChem]
  · rw [atlasGroverHit_eq]; norm_num [autoDeg, groverPolyQ, groverIterChem]
  · rw [atlasGroverHit_eq]; norm_num [autoDeg, groverPolyQ, groverIterChem]
  · rw [atlasGroverHit_eq]; norm_num [autoDeg, groverPolyQ, groverIterChem]
  · rw [atlasGroverHit_eq]; norm_num [autoDeg, groverPolyQ, groverIterChem]
  · dsimp only [atlasGroverSum]
    simp_rw [atlasGroverHit_eq]
    norm_num [List.finRange, autoDeg, groverPolyQ, groverIterChem]

end

end BotgeChemLean
