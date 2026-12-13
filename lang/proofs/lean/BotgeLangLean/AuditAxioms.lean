/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# BotgeLang Axiom Audit (`lake exe audit_axioms`)

Loads `BotgeLangLean` with `trustLevel := 0` and verifies:
* every owned theorem and definition uses only `[propext, Classical.choice, Quot.sound]`;
* no custom axioms exist in `BotgeLangLean.*`;
* `BotgeLangLean.lean` publicly imports every library module;
* every milestone theorem in `BotgeLangLean.Paper` exists and is owned by `BotgeLangLean`.
-/

open Lean

namespace BotgeLangLean.AuditAxioms

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def milestoneTheorems : List Name := [
  `BotgeLangLean.Paper.thm_dihedral_group,
  `BotgeLangLean.Paper.prop_dihedral_action,
  `BotgeLangLean.Paper.prop_temporal_bounds,
  `BotgeLangLean.Paper.prop_color_algebra,
  `BotgeLangLean.Paper.thm_budget_soundness,
  `BotgeLangLean.Paper.thm_end_to_end_budget,
  `BotgeLangLean.Paper.thm_rewrite_soundness,
  `BotgeLangLean.Paper.prop_plain_stack,
  `BotgeLangLean.Paper.rem_empty_reject
]

def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
      (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeLangLean)).getD false
  | none => false

def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeLangLean.AuditAxioms && mod != `BotgeLangLean.Main then
        mods := mods.push mod
  return mods

def badAxioms (env : Environment) (name : Name) : IO (List Name) := do
  let ctx : Core.Context := { fileName := "<audit_axioms>", fileMap := default }
  let state : Core.State := { env }
  let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx state
  return axioms.toList.filter (· ∉ allowedAxioms)

end BotgeLangLean.AuditAxioms

open BotgeLangLean.AuditAxioms in
def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeLangLean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeLangLean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeLangLean/"
  match env.getModuleIdx? `BotgeLangLean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures := failures.push s!"module {mod} is not publicly imported in BotgeLangLean.lean"
  | none =>
    failures := failures.push "missing root module BotgeLangLean"
  let mut auditedTheorems := 0
  let mut auditedDefs := 0
  for (name, info) in env.constants.map₁.toList do
    unless isOwned env name do continue
    match info with
    | .axiomInfo _ => failures := failures.push s!"custom axiom declared: {name}"
    | .thmInfo _ =>
      auditedTheorems := auditedTheorems + 1
      let bad ← badAxioms env name
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | .defnInfo _ | .opaqueInfo _ =>
      auditedDefs := auditedDefs + 1
      let bad ← badAxioms env name
      unless bad.isEmpty do
        failures := failures.push s!"{name} depends on non-standard axioms {bad}"
    | _ => pure ()
  for name in milestoneTheorems do
    match env.find? name with
    | some (.thmInfo _) =>
      unless isOwned env name do
        failures := failures.push s!"milestone theorem {name} is external"
    | _ => failures := failures.push s!"missing milestone theorem {name}"
  if failures.isEmpty then
    IO.println s!"audit_axioms: {auditedTheorems} theorems and {auditedDefs} definitions use only \
      {allowedAxioms}; {milestoneTheorems.length} milestone theorems verified."
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
