/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

/-!
# Molecular graph topology, Generalized Nitrogen Rule, and IHD (`thm:nitrogen-rule`,
`thm:ihd-cyclomatic`, `thm:reaction-ihd`)

Models neutral organic molecular graphs over `{C, H, O, N, Cl, Br, B}` with standard covalent
valences `(4, 1, 2, 3, 1, 1, 3)`, proves the Generalized Nitrogen Rule from valence handshaking,
establishes the exact cyclomatic identity `IHD = β₁ + Π`, proves full 7-element byproduct-aware
`ΔIHD` conservation across all eight templates, and verifies all 32 atlas substrates.
-/

namespace BotgeChemLean

@[expose] public section

/-- All seven elements appearing in neutral substrates and formal byproducts. -/
inductive FullAtomKind : Type
  | C | H | O | N | Cl | Br | B
  deriving DecidableEq

/-- Full 7-element atomic count vector including explicit hydrogens. -/
abbrev FullAtomBag := FullAtomKind → ℕ

/-- Standard neutral covalent valence over `{C, H, O, N, Cl, Br, B}`. -/
def covalentValence : FullAtomKind → ℕ
  | .C => 4
  | .H => 1
  | .O => 2
  | .N => 3
  | .Cl => 1
  | .Br => 1
  | .B => 3

/-- Connected neutral organic molecular graph summary with heavy-atom σ-edges and π-bonds. -/
structure MolGraph where
  /-- Full atomic counts including hydrogens. -/
  bag : FullAtomBag
  /-- Number of heavy-atom σ-bonds. -/
  edges : ℕ
  /-- Total π-bond multiplicity (double = 1, triple = 2, Kekulé aromatic = 1 per double bond). -/
  piBonds : ℕ
  /-- Connectedness bound for nonempty heavy-atom skeletons. -/
  hConn :
    1 ≤ bag .C + bag .O + bag .N + bag .Cl + bag .Br + bag .B →
      bag .C + bag .O + bag .N + bag .Cl + bag .Br + bag .B ≤ edges + 1
  /-- Valence handshaking law: sum of heavy valences equals `H + 2 * (edges + piBonds)`. -/
  hValence :
    4 * bag .C + 2 * bag .O + 3 * bag .N + bag .Cl + bag .Br + 3 * bag .B =
      bag .H + 2 * (edges + piBonds)

/-- Number of non-hydrogen vertices in a molecular graph. -/
def heavyVerts (g : MolGraph) : ℕ :=
  g.bag .C + g.bag .O + g.bag .N + g.bag .Cl + g.bag .Br + g.bag .B

/-- First Betti (cyclomatic) number `β₁ = |E_heavy| - |V_heavy| + 1`. -/
def beta1 (g : MolGraph) : ℕ :=
  g.edges + 1 - heavyVerts g

/-- Twice the index of hydrogen deficiency: `2C + 2 + N + B - H - Cl - Br`. -/
def twoIHD (f : FullAtomBag) : ℤ :=
  2 * (f .C : ℤ) + 2 + f .N + f .B - f .H - f .Cl - f .Br

/-- Exact 7-element formal neutral byproduct for each of the eight templates. -/
def fullByproduct : Fin 8 → FullAtomBag
  | 0 => fun _ => 0
  | 1 => fun | .H => 2 | .O => 1 | _ => 0
  | 2 => fun | .H => 2 | .O => 1 | _ => 0
  | 3 => fun | .H => 1 | .Cl => 1 | _ => 0
  | 4 => fun | .H => 1 | .Br => 1 | _ => 0
  | 5 => fun | .H => 2 | .O => 1 | _ => 0
  | 6 => fun _ => 0
  | 7 => fun | .H => 2 | .O => 2 | .Br => 1 | .B => 1 | _ => 0

/-- Construct a 7-element count vector from literal `(C, H, O, N, Cl, Br, B)` counts. -/
def mkFormula (c h o n cl br b : ℕ) : FullAtomBag
  | .C => c
  | .H => h
  | .O => o
  | .N => n
  | .Cl => cl
  | .Br => br
  | .B => b

/-- Exact molecular formula table matching `tab:substrates` for all 32 atlas substrates. -/
def substrateFormula (i : Fin 32) : FullAtomBag :=
  match i.1 with
  | 0 => mkFormula 4 6 0 0 0 0 0    -- 1,3-butadiene
  | 1 => mkFormula 5 8 0 0 0 0 0    -- isoprene
  | 2 => mkFormula 6 8 0 0 0 0 0    -- 1,3-cyclohexadiene
  | 3 => mkFormula 5 6 0 0 0 0 0    -- cyclopentadiene
  | 4 => mkFormula 4 2 3 0 0 0 0    -- maleic anhydride
  | 5 => mkFormula 4 6 2 0 0 0 0    -- methyl acrylate
  | 6 => mkFormula 3 3 0 1 0 0 0    -- acrylonitrile
  | 7 => mkFormula 4 6 1 0 0 0 0    -- methyl vinyl ketone
  | 8 => mkFormula 2 4 2 0 0 0 0    -- acetic acid
  | 9 => mkFormula 3 6 2 0 0 0 0    -- propanoic acid
  | 10 => mkFormula 7 6 2 0 0 0 0   -- benzoic acid
  | 11 => mkFormula 1 4 1 0 0 0 0   -- methanol
  | 12 => mkFormula 2 6 1 0 0 0 0   -- ethanol
  | 13 => mkFormula 7 8 1 0 0 0 0   -- benzyl alcohol
  | 14 => mkFormula 1 5 0 1 0 0 0   -- methylamine
  | 15 => mkFormula 2 7 0 1 0 0 0   -- ethylamine
  | 16 => mkFormula 6 7 0 1 0 0 0   -- aniline
  | 17 => mkFormula 4 9 0 1 0 0 0   -- pyrrolidine
  | 18 => mkFormula 2 4 1 0 0 0 0   -- acetaldehyde
  | 19 => mkFormula 3 6 1 0 0 0 0   -- propanal
  | 20 => mkFormula 7 6 1 0 0 0 0   -- benzaldehyde
  | 21 => mkFormula 3 6 1 0 0 0 0   -- acetone
  | 22 => mkFormula 2 3 1 0 1 0 0   -- acetyl chloride
  | 23 => mkFormula 7 5 1 0 1 0 0   -- benzoyl chloride
  | 24 => mkFormula 4 9 0 0 0 1 0   -- 1-bromobutane
  | 25 => mkFormula 7 7 0 0 0 1 0   -- benzyl bromide
  | 26 => mkFormula 6 5 0 0 0 1 0   -- bromobenzene
  | 27 => mkFormula 7 7 1 0 0 1 0   -- 4-bromoanisole
  | 28 => mkFormula 6 7 2 0 0 0 1   -- phenylboronic acid
  | 29 => mkFormula 7 9 2 0 0 0 1   -- 4-tolylboronic acid
  | 30 => mkFormula 5 8 2 0 0 0 0   -- acetylacetone
  | _ => mkFormula 5 8 4 0 0 0 0    -- dimethyl malonate

/-- Generalized Nitrogen Rule (`thm:nitrogen-rule`): valence handshaking forces odd-valent atom
counts `(H + N + B + Cl + Br)` to be even for every neutral organic molecular graph. -/
theorem thm_nitrogen_rule (g : MolGraph) :
    (g.bag .H + g.bag .N + g.bag .B + g.bag .Cl + g.bag .Br) % 2 = 0 := by
  have hv := g.hValence
  omega

/-- Exact IHD/cyclomatic identity (`thm:ihd-cyclomatic`): for every connected nonempty neutral
molecular graph over `{C, H, O, N, Cl, Br, B}`, `2 * IHD = 2 * (β₁ + Π)` and `0 ≤ twoIHD`. -/
theorem thm_ihd_cyclomatic (g : MolGraph) (hne : 1 ≤ heavyVerts g) :
    twoIHD g.bag = 2 * ((beta1 g + g.piBonds : ℕ) : ℤ) ∧ 0 ≤ twoIHD g.bag := by
  have hc := g.hConn hne
  have hv := g.hValence
  refine ⟨?_, ?_⟩
  · dsimp only [twoIHD, beta1, heavyVerts] at *
    omega
  · dsimp only [twoIHD]
    omega

/-- Reaction-level IHD conservation (`thm:reaction-ihd`): additions (`r = 0, 6`) decrease `IHD`
by exactly `1`, while all six condensations, substitutions, and couplings preserve `IHD`. -/
theorem thm_reaction_ihd_conservation (a b p : FullAtomBag) (r : Fin 8)
    (hbal : ∀ k : FullAtomKind, a k + b k = p k + fullByproduct r k) :
    if r = 0 ∨ r = 6 then twoIHD p = twoIHD a + twoIHD b - 2
    else twoIHD p = twoIHD a + twoIHD b := by
  have hC := hbal .C
  have hH := hbal .H
  have hN := hbal .N
  have hCl := hbal .Cl
  have hBr := hbal .Br
  have hB := hbal .B
  fin_cases r <;> dsimp [fullByproduct, twoIHD] at * <;> omega

/-- All 32 atlas substrates satisfy the Generalized Nitrogen Rule and have nonnegative IHD. -/
theorem thm_atlas_32_topology (i : Fin 32) :
    (substrateFormula i .H + substrateFormula i .N + substrateFormula i .B +
      substrateFormula i .Cl + substrateFormula i .Br) % 2 = 0 ∧
      0 ≤ twoIHD (substrateFormula i) := by
  fin_cases i <;> decide

end

end BotgeChemLean
