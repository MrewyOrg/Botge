/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# Axiom audit (`lake exe audit_axioms`)

Re-typechecks all `BotgeChemLean.*` declarations in the Lean kernel from scratch and verifies
that only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used and every `.tex`
label in `chemistry/docs/botge-chemistry.tex` maps to an existing audited theorem.
-/

open Lean

namespace BotgeChemLean.AuditAxioms

/-- The three standard axioms of Lean and Mathlib. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Map from each `.tex` environment label to the theorems that formalize it. -/
def texLabels : List (String × List Name) := [
  ("prop:chem-budget", [`BotgeChemLean.prop_2_1_chem_budget,
    `BotgeChemLean.prop_2_1_avoidance_nonempty]),
  ("def:substrate-map", [`BotgeChemLean.def_2_2_substrate_bucket]),
  ("def:reaction-set", [`BotgeChemLean.def_3_1_reaction_count]),
  ("thm:stoichiometry", [`BotgeChemLean.thm_3_2_stoichiometry]),
  ("thm:commutativity", [`BotgeChemLean.thm_4_1_canonPair_comm, `BotgeChemLean.thm_4_1_eval_comm]),
  ("thm:projection", [`BotgeChemLean.thm_4_2_projection_bounds,
    `BotgeChemLean.thm_4_2_projection_avoids]),
  ("prop:chem-certificate", [`BotgeChemLean.prop_5_1_table_totals]),
  ("thm:chem-grover-coverage", [`BotgeChemLean.thm_chem_grover_coverage]),
  ("thm:nitrogen-rule", [`BotgeChemLean.thm_nitrogen_rule]),
  ("thm:ihd-cyclomatic", [`BotgeChemLean.thm_ihd_cyclomatic]),
  ("thm:reaction-ihd", [`BotgeChemLean.thm_reaction_ihd_conservation]),
  ("prop:atlas-topology", [`BotgeChemLean.thm_atlas_32_topology]),
  ("thm:compat-components", [`BotgeChemLean.thm_compat_components]),
  ("thm:bipartite-regimes", [`BotgeChemLean.thm_explicit_bipartite_and_loops]),
  ("thm:stoich-nullspace", [`BotgeChemLean.thm_stoich_nullspace]),
  ("thm:atlas-grover-hit", [`BotgeChemLean.thm_atlas_grover_exact_hit]),
  ("thm:coulson-rushbrooke", [`BotgeChemLean.thm_coulson_rushbrooke]),
  ("thm:polyene-spectrum", [`BotgeChemLean.thm_polyene_spectrum]),
  ("thm:huckel-4n2", [`BotgeChemLean.thm_huckel_4n_plus_2]),
  ("thm:fock16-conservation", [`BotgeChemLean.thm_fock16_conservation]),
  ("thm:gershgorin-trotter", [`BotgeChemLean.thm_gershgorin_and_trotter]),
  ("thm:proj-single", [`BotgeChemLean.thm_projection_pushforward_single]),
  ("thm:proj-two", [`BotgeChemLean.thm_projection_pushforward_two])]

/-- Whether a declaration belongs to a `BotgeChemLean.*` module. -/
def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeChemLean)).getD false
  | none => false

/-- Every Lean library module under `dir`, excluding standalone CLI executables. -/
def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeChemLean.AuditAxioms && mod != `BotgeChemLean.ExportSpec then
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

end BotgeChemLean.AuditAxioms

open BotgeChemLean.AuditAxioms in
/-- Audit every `BotgeChemLean` declaration; exit with status `1` on any failure. -/
def main (args : List String) : IO UInt32 := do
  let writeOwnedPath ← match parseArgs args with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"audit_axioms: {err}"
      return 1
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeChemLean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeChemLean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeChemLean/"
  match env.getModuleIdx? `BotgeChemLean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures := failures.push s!"module {mod} is not publicly imported in BotgeChemLean.lean"
  | none =>
    failures := failures.push "missing root module BotgeChemLean"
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
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
