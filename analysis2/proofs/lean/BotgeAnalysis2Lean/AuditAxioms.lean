/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# Axiom audit (`lake exe audit_axioms`)

Loads the compiled `BotgeAnalysis2Lean` library via `importModules` with `trustLevel := 0` and
`OLeanLevel.private` (`setExporting false`), re-typechecking all imported `.olean` and
`.olean.private` files in the Lean kernel from scratch and auditing `private` declarations,
definitions, opaques, and theorems alike. The audit fails unless

* every theorem, definition, and opaque in a `BotgeAnalysis2Lean.*` module depends only on
  `propext`, `Classical.choice`, and `Quot.sound` (rejecting non-standard axioms);
* no `BotgeAnalysis2Lean.*` module declares an axiom;
* `BotgeAnalysis2Lean.lean` publicly imports every module under `BotgeAnalysis2Lean/`;
* every theorem label in `texLabels` maps to at least one existing owned theorem.
-/

open Lean

namespace BotgeAnalysis2Lean.AuditAxioms

/-- The three standard axioms of Lean and Mathlib. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Map from each `.tex` environment label to the theorems that formalize it. -/
def texLabels : List (String × List Name) := [
  ("thm:hilbert-complex-closed", [
    `BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_closed_range_hodge
  ]),
  ("thm:hilbert-complex-compact", [
    `BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_compactness_fredholm_resolvent
  ]),
  ("thm:mixed-hodge", [
    `BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_mixed_hodge_well_posed
  ]),
  ("thm:hodge-dirac-selfadjoint", [
    `BotgeAnalysis2Lean.Core.thm_hodge_dirac_self_adjoint
  ]),
  ("thm:hodge-dirac-spectral", [
    `BotgeAnalysis2Lean.Core.thm_hodge_dirac_spectral_functional_calculus
  ]),
  ("thm:feec-convergence", [
    `BotgeAnalysis2Lean.Core.quasi_optimal_mixed_error,
    `BotgeAnalysis2Lean.Core.thm_feec_convergence_and_spectral
  ]),
  ("thm:discrete-hodge", [
    `BotgeAnalysis2Lean.Discrete.FiniteCochainComplex.thm_discrete_hodge_helmholtz
  ]),
  ("thm:discrete-invariance-euler", [
    `BotgeAnalysis2Lean.Discrete.thm_discrete_invariance_and_euler_poincare
  ]),
  ("thm:discrete-torus", [
    `BotgeAnalysis2Lean.Discrete.thm_discrete_torus_hodge_spectrum
  ]),
  ("thm:flat-exterior-bochner", [
    `BotgeAnalysis2Lean.Flat.thm_flat_exterior_bochner
  ]),
  ("thm:sobolev-embedding-rellich-multiplier", [
    `BotgeAnalysis2Lean.Flat.thm_sobolev_embedding_rellich_multiplier
  ]),
  ("thm:flat-hodge-dirac-cohomology", [
    `BotgeAnalysis2Lean.Flat.thm_flat_hodge_dirac_cohomology,
    `BotgeAnalysis2Lean.Flat.smoothHodge_decomp,
    `BotgeAnalysis2Lean.Flat.flatDirac_spectral_functional_calculus
  ]),
  ("thm:rescaled-dft-bridge", [
    `BotgeAnalysis2Lean.Flat.thm_rescaled_dft_bridge
  ]),
  ("thm:rough-curved-hodge-dirac", [
    `BotgeAnalysis2Lean.Curved.thm_rough_curved_hodge_dirac
  ]),
  ("thm:lipschitz-garding-gaffney-spectrum", [
    `BotgeAnalysis2Lean.Curved.thm_lipschitz_garding_gaffney_spectrum
  ]),
  ("thm:curved-feec-fourier-galerkin", [
    `BotgeAnalysis2Lean.Curved.thm_curved_feec_fourier_galerkin
  ]),
  ("thm:smooth-curved-hodge", [
    `BotgeAnalysis2Lean.Curved.thm_smooth_curved_hodge
  ]),
  ("thm:flat-dolbeault-hodge", [
    `BotgeAnalysis2Lean.Kahler.thm_flat_dolbeault_hodge
  ]),
  ("thm:flat-hard-lefschetz", [
    `BotgeAnalysis2Lean.Kahler.thm_flat_hard_lefschetz
  ]),
  ("thm:curved-kahler-identities", [
    `BotgeAnalysis2Lean.Kahler.thm_curved_kahler_identities
  ]),
  ("thm:curved-kahler-hodge", [
    `BotgeAnalysis2Lean.Kahler.thm_curved_kahler_hodge
  ]),
  ("thm:curved-hodge-riemann", [
    `BotgeAnalysis2Lean.Kahler.thm_curved_hodge_riemann
  ]),
  ("thm:curved-bochner-rigidity", [
    `BotgeAnalysis2Lean.Frontiers.thm_curved_bochner_rigidity
  ]),
  ("thm:heat-mckean-singer", [
    `BotgeAnalysis2Lean.Frontiers.thm_heat_mckean_singer
  ]),
  ("thm:witten-twisted-hodge", [
    `BotgeAnalysis2Lean.Frontiers.thm_witten_twisted_hodge
  ]),
  ("thm:akm-kato-dirac", [
    `BotgeAnalysis2Lean.Frontiers.thm_akm_kato_dirac
  ])
]

/-- Whether a declaration belongs to a `BotgeAnalysis2Lean.*` module. -/
def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeAnalysis2Lean)).getD false
  | none => false

/-- Every Lean library module under `dir`, excluding standalone CLI executables. -/
def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeAnalysis2Lean.AuditAxioms && mod != `BotgeAnalysis2Lean.ExportSpec then
        mods := mods.push mod
  return mods

/-- Merge a cached axiom list into an accumulator. -/
def insertArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

abbrev CollectM := ReaderT Environment <| StateM (NameMap (Array Name))

/-- Axioms of one constant. The map is shared, so each constant is visited once. -/
partial def collectOne (name : Name) : CollectM (Array Name) := do
  if let some axs := (← get).find? name then
    return axs
  modify fun seen => seen.insert name #[]
  let env ← read
  let absorb (acc : NameSet) (e : Expr) : CollectM NameSet :=
    e.getUsedConstants.foldlM (init := acc) fun acc n => do
      return insertArray acc (← collectOne n)
  let acc ← match env.find? name with
    | some (.axiomInfo v) => absorb (({} : NameSet).insert name) v.type
    | some (.defnInfo v) => absorb (← absorb {} v.type) v.value
    | some (.thmInfo v) => absorb (← absorb {} v.type) v.value
    | some (.opaqueInfo v) => absorb (← absorb {} v.type) v.value
    | some (.quotInfo _) => pure {}
    | some (.ctorInfo v) => absorb {} v.type
    | some (.recInfo v) => absorb {} v.type
    | some (.inductInfo v) => do
      let acc ← absorb {} v.type
      v.ctors.foldlM (init := acc) fun acc ctor => do
        return insertArray acc (← collectOne ctor)
    | none => pure {}
  let result := acc.toArray.qsort Name.lt
  modify fun seen => seen.insert name result
  return result

/-- Axiom set of every name, computed in one shared cache. -/
def collectCached (env : Environment) (names : Array Name) : NameMap (Array Name) :=
  let go : CollectM Unit := names.forM fun name => discard <| collectOne name
  ((go.run env).run {}).2

/-- The non-standard axioms in a cached axiom list. -/
def badAxioms (axs : Array Name) : List Name :=
  axs.toList.filter (· ∉ allowedAxioms)

/-- Parse optional `--write-owned PATH` CLI flag. -/
def parseArgs : List String → Except String (Option System.FilePath)
  | [] => .ok none
  | ["--write-owned", path] => .ok (some path)
  | _ => .error "usage: audit_axioms [--write-owned PATH]"

/-- Write non-private, non-internal owned theorem/definition names to `path`, verifying all
`required` tex theorems are included. -/
def writeOwnedDecls (env : Environment) (path : System.FilePath) (required : List Name) :
    IO Unit := do
  let mut owned : Array Name := #[]
  let mut ownedSet : NameSet := {}
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    if isPrivateName name || name.isInternal then continue
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      owned := owned.push name
      ownedSet := ownedSet.insert name
    | _ => pure ()
  for req in required do
    unless ownedSet.contains req do
      throw <|
        IO.userError s!"audit_axioms: required theorem {req} missing from owned export list"
  let sorted := owned.qsort Name.lt
  let text := String.intercalate "\n" (sorted.toList.map toString) ++ "\n"
  IO.FS.writeFile path text

end BotgeAnalysis2Lean.AuditAxioms

open BotgeAnalysis2Lean.AuditAxioms in
/-- Audit every `BotgeAnalysis2Lean` declaration; exit with status `1` on any failure. -/
def main (args : List String) : IO UInt32 := do
  let writeOwnedPath ← match parseArgs args with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"audit_axioms: {err}"
      return 1
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeAnalysis2Lean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeAnalysis2Lean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeAnalysis2Lean/"
  match env.getModuleIdx? `BotgeAnalysis2Lean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures :=
          failures.push s!"module {mod} is not publicly imported in BotgeAnalysis2Lean.lean"
  | none =>
    failures := failures.push "missing root module BotgeAnalysis2Lean"
  let mut auditedTheorems := 0
  let mut auditedDefs := 0
  let mut todo : Array Name := #[]
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => todo := todo.push name
    | _ => pure ()
  let cache := collectCached env todo
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    match info with
    | .axiomInfo _ => failures := failures.push s!"custom axiom declared: {name}"
    | .thmInfo _ =>
      auditedTheorems := auditedTheorems + 1
      let bad := badAxioms (cache.getD name #[])
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | .defnInfo _ | .opaqueInfo _ =>
      auditedDefs := auditedDefs + 1
      let bad := badAxioms (cache.getD name #[])
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | _ => pure ()
  for (label, names) in texLabels do
    if names.isEmpty then
      failures := failures.push s!"tex label {label} has no audited theorem"
    for name in names do
      match env.find? name with
      | some (.thmInfo _) =>
        unless isOwned env name do
          failures := failures.push s!"tex label {label}: external theorem {name}"
      | _ => failures := failures.push s!"tex label {label}: missing theorem {name}"
  if failures.isEmpty then
    if let some path := writeOwnedPath then
      writeOwnedDecls env path (texLabels.flatMap Prod.snd)
    IO.println s!"audit_axioms: {auditedTheorems} theorems and {auditedDefs} definitions use only \
      {allowedAxioms}; {texLabels.length} tex labels mapped."
    for (label, names) in texLabels do
      for name in names do
        let all := cache.getD name #[]
        IO.println s!"axioms {name}  -- {label}: {all.toList}"
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
