/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeChemLean.Budget
public import BotgeChemLean.Commutativity
public import BotgeChemLean.HuckelTheory
public import BotgeChemLean.MolecularGraph
public import BotgeChemLean.Projection
public import BotgeChemLean.ProjectionTheory
public import BotgeChemLean.QuantumChemistry
public import BotgeChemLean.ReactionNetwork
public import BotgeChemLean.Stoichiometry

/-!
# Consolidated paper theorem registry (`botge-chemistry.tex`)

Imports every Part I and Part II formalization module of the Botge organic chemistry specification
and exports unified summary witnesses covering the finite atlas invariants.
-/

namespace BotgeChemLean

@[expose] public section

/-- Consolidated Part I atlas certification witness (pool counts, Grover-5 coverage). -/
theorem paper_part1_certificate :
    Fintype.card (Fin 8) = 8 ∧
      (32 + 18 + 36 + 16 + 12 + 32 + 12 + 8 = 166 ∧
        2 * 166 = 332 ∧
        3930 + 858 = 4788 ∧
        332 + 4788 = 5120 ∧
        32 * 32 * 5 = 5120) ∧
      (allRowsCovered = true ∧ autoSymmetric = true ∧ autoTotal = 166) :=
  ⟨def_3_1_reaction_count, prop_5_1_table_totals, thm_chem_grover_coverage⟩

/-- Consolidated Part II finite-atlas witness: topology of all 32 substrates, `(20, 8, 4)`
connected components, bipartite explicit regimes vs `base` loops, and exact Grover-5 hit law. -/
theorem paper_part2_atlas_summary :
    (∀ i : Fin 32,
      (substrateFormula i .H + substrateFormula i .N + substrateFormula i .B +
        substrateFormula i .Cl + substrateFormula i .Br) % 2 = 0 ∧
        0 ≤ twoIHD (substrateFormula i)) ∧
    (componentCard 0 = 20 ∧ componentCard 1 = 8 ∧ componentCard 2 = 4 ∧
      noCrossComponentEdges = true ∧ componentsConnected = true) ∧
    (∀ i : Fin 32, (27 : ℚ) / 32 ≤ atlasGroverHit i) ∧
    atlasGroverSum / 32 = 4010665 / 4194304 :=
  ⟨thm_atlas_32_topology,
    thm_compat_components,
    thm_atlas_grover_exact_hit.1,
    thm_atlas_grover_exact_hit.2.2.2.2.2⟩

end

end BotgeChemLean
