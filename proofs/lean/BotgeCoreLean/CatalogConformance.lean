/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.CatalogRestore

/-!
# Catalog Restore Conformance Trace Runner

`catalog_traces FILE` replays every random trace in `FILE`, one per line, through
`BotgeCoreLean.CatalogRestore` and prints each trace's outcomes joined by `;`. The Rust test
`conformance_random_catalog_traces_match_lean_specification` in
`crates/botge-storage/src/catalog_history/tests.rs` writes the traces and runs them against a real
database; `scripts/botge_dev/proofs/core.py` compares the two. Steps are separated by `,` and their
fields by spaces.

| Step | Fields |
| --- | --- |
| `A` (add) | emote ID, name, detail |
| `R` (remove) | emote ID |
| `S` (save settings) | policy |
| `U` (untracked add) | emote ID, name, detail |
| `P` (preview) | revision |
| `X` (restore) | revision, expected current revision, scope `A` (all) or `S` (settings only) |

An ordinary edit refused because the live catalog drifted from its history prints `Drift`.

Each outcome is followed by the retained revisions, newest first, the live policy and the live
additions as `ID:name:detail`, so every step compares the whole store.
-/

namespace BotgeCoreLean.CatalogConformance

open BotgeCoreLean.CatalogRestore

inductive Op where
  | Add (e : Emote)
  | Remove (id : Nat)
  | Settings (settings : Nat)
  | Untracked (e : Emote)
  | Preview (revision : Nat)
  | Restore (revision expected : Nat) (scope : Scope)

def fmtName (n : Nat) : String := s!"e{n}"

def fmtList (l : List String) : String := ".".intercalate l

def fmtAdd : AddOutcome → String
  | .Added => "Added"
  | .DuplicateId => "DuplicateId"
  | .DuplicateName => "DuplicateName"
  | .Full => "Full"

def fmtRestore : RestoreOutcome → String
  | .Restored r => s!"Restored({r})"
  | .Stale => "Stale"
  | .Missing => "Missing"
  | .Unchanged => "Unchanged"
  | .AdditionsDisabled => "AdditionsDisabled"

def fmtPreview : Option Preview → String
  | none => "None"
  | some p =>
    let names := fun (l : List Nat) => fmtList (l.map fmtName)
    s!"Preview({p.currentRevision},{p.targetRevision},{names p.added},{names p.removed}," ++
      s!"{names p.updated},{p.orderChanged},{p.currentSettings},{p.restoredSettings})"

def fmtStore (s : Store) : String :=
  let revisions := fmtList (s.history.map (toString ·.1))
  let additions := fmtList (s.live.additions.map fun e => s!"{e.id}:{fmtName e.name}:{e.detail}")
  s!"r={revisions}|s={s.live.settings}|a={additions}"

/-- Formats an ordinary edit's outcome, or `Drift` when it was refused for drift. -/
def fmtEdit {β : Type} (fmt : β → String) : Option β → String
  | some out => fmt out
  | none => "Drift"

def runOp (s : Store) : Op → Store × String
  | .Add e => let (s', out) := addEmote s e; (s', fmtEdit fmtAdd out)
  | .Remove x => let (s', out) := removeEmote s x; (s', fmtEdit toString out)
  | .Settings st => let (s', out) := saveSettings s st; (s', fmtEdit (fun () => "Saved") out)
  | .Untracked e => (untrackedAdd s e, "Written")
  | .Preview r => (s, fmtPreview (preview s r))
  | .Restore r e sc => let (s', out) := restore s r e sc; (s', fmtRestore out)

def parseOp (step : String) : Option Op := do
  match step.splitOn " " with
  | ["A", i, n, d] => return .Add ⟨← i.toNat?, ← n.toNat?, ← d.toNat?⟩
  | ["R", i] => return .Remove (← i.toNat?)
  | ["S", st] => return .Settings (← st.toNat?)
  | ["U", i, n, d] => return .Untracked ⟨← i.toNat?, ← n.toNat?, ← d.toNat?⟩
  | ["P", r] => return .Preview (← r.toNat?)
  | ["X", r, e, "A"] => return .Restore (← r.toNat?) (← e.toNat?) .all
  | ["X", r, e, "S"] => return .Restore (← r.toNat?) (← e.toNat?) .settingsOnly
  | _ => none

def runTrace (ops : List Op) : List String :=
  let step := fun (acc : Store × Array String) op =>
    let (s', out) := runOp acc.1 op
    (s', acc.2.push s!"{out}|{fmtStore s'}")
  (ops.foldl step (Store.empty, #[])).2.toList

end BotgeCoreLean.CatalogConformance

open BotgeCoreLean.CatalogConformance in
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      match (line.splitOn ",").mapM parseOp with
      | some ops => IO.println (";".intercalate (runTrace ops))
      | none =>
        IO.eprintln s!"unreadable trace: {line}"
        return 1
    return 0
  | _ =>
    IO.eprintln "usage: catalog_traces FILE"
    return 2
