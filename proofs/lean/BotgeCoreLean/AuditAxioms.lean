/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import Lean

/-!
# Core Axiom Audit (`lake exe audit_axioms`)

Loads `BotgeCoreLean` with `trustLevel := 0` and `OLeanLevel.private` (`setExporting false`) and
verifies that:
* every owned theorem, definition, and opaque uses only `[propext, Classical.choice, Quot.sound]`;
* no `BotgeCoreLean.*` module declares a custom axiom;
* `BotgeCoreLean.lean` publicly imports every library module under `BotgeCoreLean/`;
* every listed milestone theorem (tickets, stack controls and catalog restore) exists and is
  owned by `BotgeCoreLean`.
-/

open Lean

namespace BotgeCoreLean.AuditAxioms

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def milestoneTheorems : List Name := [
  `BotgeCoreLean.Tickets.table_card_le_max_issue,
  `BotgeCoreLean.Tickets.table_card_le_max_issueDerived,
  `BotgeCoreLean.Tickets.table_card_le_max_redeem,
  `BotgeCoreLean.Tickets.table_card_le_max_rotateWhen,
  `BotgeCoreLean.Tickets.owner_live_le_max_issue,
  `BotgeCoreLean.Tickets.owner_live_le_max_issueDerived,
  `BotgeCoreLean.Tickets.owner_live_le_max_rotateWhen,
  `BotgeCoreLean.Tickets.single_use_retire_redeem,
  `BotgeCoreLean.Tickets.single_use_retire_rotateWhen,
  `BotgeCoreLean.Tickets.owner_non_interference,
  `BotgeCoreLean.Tickets.issue_derived_source_survives_and_dominates,
  `BotgeCoreLean.StackControls.guild_non_interference,
  `BotgeCoreLean.StackControls.draft_commit_at_most_once,
  `BotgeCoreLean.CatalogRestore.restore_refusal_keeps_store,
  `BotgeCoreLean.CatalogRestore.restore_stale_never_writes,
  `BotgeCoreLean.CatalogRestore.restore_sets_live,
  `BotgeCoreLean.CatalogRestore.tracked_edits,
  `BotgeCoreLean.CatalogRestore.tracked_restore,
  `BotgeCoreLean.CatalogRestore.drifted_edit_keeps_store,
  `BotgeCoreLean.CatalogRestore.tracked_not_drifted,
  `BotgeCoreLean.CatalogRestore.restored_is_tracked,
  `BotgeCoreLean.CatalogRestore.drifted_restore_not_disabled,
  `BotgeCoreLean.CatalogRestore.nodupIds_edits,
  `BotgeCoreLean.CatalogRestore.nodupIds_restore,
  `BotgeCoreLean.CatalogRestore.preview_additions_unchanged_iff,
  `BotgeCoreLean.CatalogRestore.preview_matches_restore,
  `BotgeCoreLean.ControlState.recordDeploy_nodup,
  `BotgeCoreLean.ControlState.recordDeploy_length_le,
  `BotgeCoreLean.ControlState.recordDeploy_current_mem_history,
  `BotgeCoreLean.ControlState.recordDeploy_previous_is_prior_current,
  `BotgeCoreLean.ControlState.recordDeploy_service_non_interference,
  `BotgeCoreLean.ControlState.rollback_service_non_interference,
  `BotgeCoreLean.ControlState.rollback_preserves_history,
  `BotgeCoreLean.ControlState.rollback_explicit_requires_history,
  `BotgeCoreLean.ControlState.rollback_implicit_advances_index,
  `BotgeCoreLean.ControlState.protected_contains_current_and_history,
  `BotgeCoreLean.ControlState.step_preserves_invariants,
  `BotgeCoreLean.ControlState.update_policy_soundness,
  `BotgeCoreLean.GuessProtocol.guess_limited_len_le_hint,
  `BotgeCoreLean.GuessProtocol.guess_stale_generation_noop,
  `BotgeCoreLean.GuessProtocol.guess_state_clears_wrong,
  `BotgeCoreLean.GuessProtocol.guess_wrong_only_in_round,
  `BotgeCoreLean.GuessProtocol.guess_error_closes_session,
  `BotgeCoreLean.GuessProtocol.guess_leave_resets_and_fences,
  `BotgeCoreLean.GuessProtocol.guess_match_result_sound,
  `BotgeCoreLean.GuessProtocol.guess_reconnect_backoff_bounded,
  `BotgeCoreLean.CatalogSync.watch_backoff_bounded_and_resets,
  `BotgeCoreLean.CatalogSync.watch_reconnect_triggers_catchup,
  `BotgeCoreLean.CatalogSync.watch_changed_triggers_refresh,
  `BotgeCoreLean.CatalogSync.watch_nonmember_stops_without_retry,
  `BotgeCoreLean.CatalogSync.catalog_stale_epoch_ignored,
  `BotgeCoreLean.CatalogSync.selection_bounded_by_max_batch,
  `BotgeCoreLean.CatalogSync.batch_retains_only_failures,
  `BotgeCoreLean.CatalogSync.dirty_guard_blocks_silent_nav
]

def isOwned (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot == `BotgeCoreLean)).getD false
  | none => false

def discoverLibraryModules (dir : System.FilePath) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for path in ← System.FilePath.walkDir dir do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str .anonymous
      if mod != `BotgeCoreLean.AuditAxioms && mod != `BotgeCoreLean.Conformance &&
          mod != `BotgeCoreLean.CatalogConformance &&
          mod != `BotgeCoreLean.ControlConformance &&
          mod != `BotgeCoreLean.GuessConformance &&
          mod != `BotgeCoreLean.CatalogSyncConformance then
        mods := mods.push mod
  return mods

def badAxioms (env : Environment) (name : Name) : IO (List Name) := do
  let ctx : Core.Context := { fileName := "<audit_axioms>", fileMap := default }
  let state : Core.State := { env }
  let (axioms, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO ctx state
  return axioms.toList.filter (· ∉ allowedAxioms)

/-- Parse optional `--write-owned PATH` CLI flag. -/
def parseArgs : List String → Except String (Option System.FilePath)
  | [] => .ok none
  | ["--write-owned", path] => .ok (some path)
  | _ => .error "usage: audit_axioms [--write-owned PATH]"

/-- Write non-private, non-internal owned theorem/definition names to `path`, verifying all
`required` milestone theorems are included. -/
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

end BotgeCoreLean.AuditAxioms

open BotgeCoreLean.AuditAxioms in
def main (args : List String) : IO UInt32 := do
  let writeOwnedPath ← match parseArgs args with
    | .ok p => pure p
    | .error err =>
      IO.eprintln s!"audit_axioms: {err}"
      return 1
  initSearchPath (← findSysroot)
  let rawEnv ← importModules #[{ module := `BotgeCoreLean, importAll := true }] {}
    (trustLevel := 0) (level := .private)
  let env := rawEnv.setExporting false
  let mut failures : Array String := #[]
  let discovered ← discoverLibraryModules "BotgeCoreLean"
  if discovered.isEmpty then
    failures := failures.push "no library modules found under BotgeCoreLean/"
  match env.getModuleIdx? `BotgeCoreLean with
  | some rootIdx =>
    let rootImports := env.header.moduleData[rootIdx.toNat]!.imports
    for mod in discovered do
      unless rootImports.any fun imp ↦ imp.module == mod && imp.isExported && !imp.isMeta do
        failures := failures.push s!"module {mod} is not publicly imported in BotgeCoreLean.lean"
  | none =>
    failures := failures.push "missing root module BotgeCoreLean"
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
    if let some path := writeOwnedPath then
      writeOwnedDecls env path milestoneTheorems
    IO.println s!"audit_axioms: {auditedTheorems} theorems and {auditedDefs} definitions use only \
      {allowedAxioms}; {milestoneTheorems.length} milestone theorems verified."
    return 0
  for failure in failures do
    IO.eprintln s!"audit_axioms: {failure}"
  return 1
