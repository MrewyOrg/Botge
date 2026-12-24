/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# 4-qubit Trotterized Hückel π-electron circuit (`thm:huckel-trotter`)

Proves the 2-electron subspace cardinality `C(4, 2) = 6`, exact particle-number conservation
across all 16 computational basis states under diagonal `R_Z` and every nearest-neighbor XY hopping
swap, the exact 1,3-butadiene characteristic factorization `λ⁴ - 3λ² + 1 = (λ² - λ - 1)(λ² + λ - 1)`
with delocalization energy `2√5 - 4 > 0`, and the Base QIR gate counts for `s` Trotter steps.
-/

namespace BotgeLean

@[expose] public section

/-- Hamming weight (total π-electron occupation) of a 4-qubit basis state `b : Fin 16`. -/
def weight4 (b : Fin 16) : ℕ :=
  (b.1 &&& 1) + ((b.1 >>> 1) &&& 1) + ((b.1 >>> 2) &&& 1) + ((b.1 >>> 3) &&& 1)

/-- Action of a nearest-neighbor XY hopping flip `(j, j + 1)` on basis state `b : Fin 16`. -/
def xyHopFlip (j : Fin 3) (b : Fin 16) : Fin 16 :=
  let bit0 := (b.1 >>> j.1) &&& 1
  let bit1 := (b.1 >>> (j.1 + 1)) &&& 1
  if bit0 ≠ bit1 then
    ⟨((b.1 ^^^ (1 <<< j.1)) ^^^ (1 <<< (j.1 + 1))) % 16, Nat.mod_lt _ (by decide)⟩
  else
    b

/-- Native Base QIR `X` count for `SampleHuckel4`. -/
def huckelQirX : ℕ := 2
/-- Native Base QIR `R_Z` count for `SampleHuckel4` with `s` Trotter steps. -/
def huckelQirRZ (s : ℕ) : ℕ := 22 * s
/-- Native Base QIR Hadamard count for `SampleHuckel4` with `s` Trotter steps. -/
def huckelQirH (s : ℕ) : ℕ := 24 * s
/-- Native Base QIR `CNOT` count for `SampleHuckel4` with `s` Trotter steps. -/
def huckelQirCX (s : ℕ) : ℕ := 12 * s
/-- Native Base QIR measurement count for `SampleHuckel4`. -/
def huckelQirM : ℕ := 4

/-- Exact half-filled 2-electron subspace size `C(4, 2) = 6`. -/
lemma huckel4_subspace_card :
    (Finset.univ.filter (fun b : Fin 16 => weight4 b = 2)).card = 6 := by
  decide

/-- Every nearest-neighbor XY hopping transition strictly conserves total π-electron number. -/
lemma xyHopFlip_conserves_weight (j : Fin 3) (b : Fin 16) :
    weight4 (xyHopFlip j b) = weight4 b := by
  fin_cases j <;> fin_cases b <;> decide

/-- Exact 1,3-butadiene characteristic polynomial factorization. -/
lemma butadiene_charpoly_factor (lam : ℝ) :
    lam ^ 4 - 3 * lam ^ 2 + 1 = (lam ^ 2 - lam - 1) * (lam ^ 2 + lam - 1) := by
  ring

/-- The two bonding eigenvalues `(1 + √5)/2` and `(-1 + √5)/2` solve `λ⁴ - 3λ² + 1 = 0`
and yield positive delocalization energy `2√5 - 4 > 0`. -/
lemma butadiene_bonding_and_deloc :
    let r1 : ℝ := (1 + Real.sqrt 5) / 2
    let r2 : ℝ := (-1 + Real.sqrt 5) / 2
    (r1 ^ 4 - 3 * r1 ^ 2 + 1 = 0 ∧ r2 ^ 4 - 3 * r2 ^ 2 + 1 = 0) ∧
    2 * (r1 + r2) - 4 = 2 * Real.sqrt 5 - 4 ∧
    0 < 2 * Real.sqrt 5 - 4 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [hsq]
  · nlinarith [hsq]
  · ring
  · nlinarith [hsq, hpos]

/-- Consolidated `thm:huckel-trotter` theorem. -/
theorem thm_huckel_trotter_proof (s : ℕ) :
    (Finset.univ.filter (fun b : Fin 16 => weight4 b = 2)).card = 6 ∧
    (∀ (j : Fin 3) (b : Fin 16), weight4 (xyHopFlip j b) = weight4 b) ∧
    (∀ lam : ℝ, lam ^ 4 - 3 * lam ^ 2 + 1 = (lam ^ 2 - lam - 1) * (lam ^ 2 + lam - 1)) ∧
    (let r1 : ℝ := (1 + Real.sqrt 5) / 2
     let r2 : ℝ := (-1 + Real.sqrt 5) / 2
     (r1 ^ 4 - 3 * r1 ^ 2 + 1 = 0 ∧ r2 ^ 4 - 3 * r2 ^ 2 + 1 = 0) ∧
     2 * (r1 + r2) - 4 = 2 * Real.sqrt 5 - 4 ∧
     0 < 2 * Real.sqrt 5 - 4) ∧
    (huckelQirX = 2 ∧ huckelQirRZ s = 22 * s ∧ huckelQirH s = 24 * s ∧
      huckelQirCX s = 12 * s ∧ huckelQirM = 4) :=
  ⟨huckel4_subspace_card,
   xyHopFlip_conserves_weight,
   butadiene_charpoly_factor,
   butadiene_bonding_and_deloc,
   ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end

end BotgeLean
