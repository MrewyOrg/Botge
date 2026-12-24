/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# Axiom audit (`lake exe audit_axioms`)

Loads the compiled `BotgeLean` library via `importModules` with `trustLevel := 0` and
`OLeanLevel.private` (`setExporting false`), re-typechecking all imported `.olean` and
`.olean.private` files in the Lean kernel from scratch and auditing `private` declarations,
definitions, opaques, and theorems alike. The audit fails unless

* every theorem, definition, and opaque in a `BotgeLean.*` module depends only on `propext`,
  `Classical.choice`, and `Quot.sound` (rejecting `sorryAx`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, and any custom axiom);
* no `BotgeLean.*` module declares an axiom;
* `BotgeLean.lean` publicly imports every module under `BotgeLean/`;
* every theorem, proposition, lemma, corollary, remark, and definition label of
  `quantum/docs/botge-quantum.tex` maps to at least one existing owned theorem in `texLabels`.

`scripts/botge_dev/proofs/quantum_tex.py` parses `texLabels` to check that the `.tex` and this
table stay in sync. Running this executable avoids `#print axioms`, which the hash-command linter
rejects.
-/

open Lean

namespace BotgeLean.AuditAxioms

/-- The three standard axioms of Lean and Mathlib. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Map from each `.tex` environment label to the theorems that formalize it. -/
def texLabels : List (String × List Name) := [
  ("def:spectral-bell", [`BotgeLean.Paper.def_spectral_bell]),
  ("thm:qft-dft", [`BotgeLean.Paper.thm_qft_dft]),
  ("prop:compile", [`BotgeLean.Paper.prop_compile]),
  ("thm:spectral", [`BotgeLean.Paper.thm_spectral]),
  ("cor:entanglement", [`BotgeLean.Paper.cor_entanglement]),
  ("cor:sampling", [`BotgeLean.Paper.cor_sampling]),
  ("prop:budget", [`BotgeLean.Paper.prop_budget]),
  ("thm:rejection", [`BotgeLean.Paper.thm_rejection]),
  ("prop:certificate", [`BotgeLean.Paper.prop_certificate]),
  ("def:order", [`BotgeLean.Paper.def_order]),
  ("rem:operations", [`BotgeLean.Paper.rem_operations]),
  ("thm:weyl-heisenberg", [`BotgeLean.Paper.thm_weyl_heisenberg]),
  ("thm:bell-tsirelson", [`BotgeLean.Paper.thm_bell_tsirelson]),
  ("thm:fejer-analysis", [`BotgeLean.Paper.thm_fejer_analysis]),
  ("thm:rejection-moments", [`BotgeLean.Paper.thm_rejection_moments]),
  ("thm:metaplectic", [`BotgeLean.Paper.thm_metaplectic]),
  ("thm:talbot-gauss", [`BotgeLean.Paper.thm_talbot_gauss]),
  ("thm:talbot-revival", [`BotgeLean.Paper.thm_talbot_revival]),
  ("thm:talbot-circuit", [`BotgeLean.Paper.thm_talbot_circuit]),
  ("prop:talbot-certificate", [`BotgeLean.Paper.prop_talbot_certificate]),
  ("thm:quad-ghz", [`BotgeLean.Paper.thm_quad_ghz]),
  ("thm:qaoa-schedule", [`BotgeLean.Paper.thm_qaoa_schedule]),
  ("thm:grover-mask", [`BotgeLean.Paper.thm_grover_mask]),
  ("thm:huckel-trotter", [`BotgeLean.Paper.thm_huckel_trotter])]

/-- Whether a declaration belongs to a `BotgeLean.*` module. -/
def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeLean)).getD false
  | none => false

/-- Every Lean library module under `dir`, excluding standalone CLI executables. -/
def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeLean.AuditAxioms && mod != `BotgeLean.ExportSpec then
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

end BotgeLean.AuditAxioms

open BotgeLean.AuditAxioms in
/-- Audit every `BotgeLean` declaration; exit with status `1` on any failure. -/
def main (args : List String) : IO UInt32 := do
  let writeOwnedPath ← match parseArgs args with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"audit_axioms: {err}"
      return 1
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeLean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeLean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeLean/"
  match env.getModuleIdx? `BotgeLean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures := failures.push s!"module {mod} is not publicly imported in BotgeLean.lean"
  | none =>
    failures := failures.push "missing root module BotgeLean"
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
        IO.println s!"#print axioms {name}  -- {label}: {all.toList}"
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
