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
  ("def:spectral-bell", [`BotgeLean.def_spectral_bell]),
  ("thm:qft-dft", [`BotgeLean.thm_qft_dft, `BotgeLean.dft_delta]),
  ("prop:compile", [`BotgeLean.prop_compile, `BotgeLean.prop_compile_sharp]),
  ("thm:spectral", [`BotgeLean.thm_spectral_geom]),
  ("cor:entanglement", [`BotgeLean.cor_entanglement, `BotgeLean.cor_entanglement_entropy]),
  ("cor:sampling", [`BotgeLean.cor_sampling]),
  ("prop:budget", [`BotgeLean.prop_4_1_budget, `BotgeLean.prop_4_1_admissible,
    `BotgeLean.prop_4_1_card_admissible, `BotgeLean.mem_admissibleTriples,
    `BotgeLean.prop_4_1_reachable, `BotgeLean.prop_4_1_card_widths]),
  ("thm:rejection", [`BotgeLean.thm_rejection, `BotgeLean.q0_gt_sinc]),
  ("prop:certificate", [`BotgeLean.prop_certificate]),
  ("def:order", [`BotgeLean.def_order]),
  ("rem:operations", [`BotgeLean.rem_operations])]

/-- Whether a declaration belongs to a `BotgeLean.*` module. -/
def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeLean)).getD false
  | none => false

/-- Every Lean library module under `dir`, excluding `BotgeLean.AuditAxioms`. -/
def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeLean.AuditAxioms then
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

end BotgeLean.AuditAxioms

open BotgeLean.AuditAxioms in
/-- Audit every `BotgeLean` declaration; exit with status `1` on any failure. -/
def main : IO UInt32 := do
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
