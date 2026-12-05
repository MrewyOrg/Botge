/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.StackControls

/-!
# Deterministic Conformance Trace Runner

Executes the same 12-step trace as `crates/botge-app/src/tickets/tests.rs` and prints canonical
`step i: ...` lines for comparison in `scripts/botge_dev/proofs/core.py`.

With `--traces FILE`, it instead replays every random trace in `FILE`, one per line, and prints
each trace's outcomes joined by `;`. The Rust test
`conformance_random_traces_match_lean_specification` writes the traces in this format: steps are
separated by `,` and their fields by spaces.

| Step | Fields |
| --- | --- |
| `I` (issue) | owner, guild, control, time |
| `R` (read) | owner, guild, token, time |
| `E` (edit draft) | owner, guild, source token, time |
| `T` (rotate) | owner, guild, token, next control or `N`, time |
| `S` (save draft) | owner, guild, token, time |
| `D` (redeem) | owner, guild, token, time |

Controls are `P` (page), `F` (form), `D1` and `D0` (prepared and unprepared draft) and `X`
(delete).
-/

namespace BotgeCoreLean.Conformance

open BotgeCoreLean.Tickets
open BotgeCoreLean.StackControls

inductive TraceOp where
  | Issue (owner guild : Nat) (ctrl : Control) (now : Nat)
  | Read (owner guild tok now : Nat)
  | EditDraft (owner guild source now : Nat)
  | Rotate (owner guild tok : Nat) (next : Option Control) (now : Nat)
  | SaveDraft (owner guild tok now : Nat)
  | Redeem (owner guild tok now : Nat)

def fmtProblem : TicketProblem → String
  | .Busy => "Busy"
  | .Stale => "Stale"
  | .Owner => "Owner"

def fmtControl : Control → String
  | .Page => "Page"
  | .Form => "Form"
  | .Draft true => "Draft(true)"
  | .Draft false => "Draft(false)"
  | .Delete => "Delete"

def fmtTok (n : Nat) : String :=
  s!"t{n}"

def runOp (table : StackTable) (counter : Nat) (op : TraceOp) :
    StackTable × Nat × String :=
  match op with
  | .Issue o g ctrl now =>
    let fresh := counter + 1
    match issueStack table o g ctrl now fresh with
    | (t', .ok tok) => (t', fresh, s!"Ok({fmtTok tok})")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")
  | .Read o g tok now =>
    match readStack table o g tok now with
    | (t', .ok c) => (t', counter, s!"Ok({fmtControl c})")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")
  | .EditDraft o g source now =>
    let fresh := counter + 1
    match editDraft table o g source now fresh with
    | (t', .ok tok) => (t', fresh, s!"Ok({fmtTok tok})")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")
  | .Rotate o g tok next now =>
    let fresh := counter + 1
    match rotateStack table o g tok next now fresh with
    | (t', .ok (some newTok)) => (t', fresh, s!"Ok(Some({fmtTok newTok}))")
    | (t', .ok none) => (t', counter, "Ok(None)")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")
  | .SaveDraft o g tok now =>
    let fresh := counter + 1
    match saveDraft table o g tok now fresh with
    | (t', .ok retry) => (t', fresh, s!"Ok({fmtTok retry})")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")
  | .Redeem o g tok now =>
    match rotateStack table o g tok none now counter with
    | (t', .ok _) => (t', counter, "Ok(Redeemed)")
    | (t', .error e) => (t', counter, s!"Err({fmtProblem e})")

def sampleTrace : List TraceOp := [
  .Issue 1 10 (.Draft true) 0,
  .Read 2 10 1 10,
  .Read 1 20 1 10,
  .Rotate 1 20 1 (some .Page) 10,
  .EditDraft 1 10 1 250,
  .SaveDraft 1 10 1 310,
  .SaveDraft 1 10 3 320,
  .SaveDraft 1 10 1 320,
  .Redeem 1 10 2 320,
  .Redeem 1 10 2 321,
  .Issue 1 10 .Delete 321,
  .Rotate 1 10 4 none 441
]

def parseControl : String → Option Control
  | "P" => some .Page
  | "F" => some .Form
  | "D1" => some (.Draft true)
  | "D0" => some (.Draft false)
  | "X" => some .Delete
  | _ => none

def parseNext : String → Option (Option Control)
  | "N" => some none
  | code => (parseControl code).map some

def parseOp (step : String) : Option TraceOp := do
  match step.splitOn " " with
  | ["I", o, g, c, n] => return .Issue (← o.toNat?) (← g.toNat?) (← parseControl c) (← n.toNat?)
  | ["R", o, g, t, n] => return .Read (← o.toNat?) (← g.toNat?) (← t.toNat?) (← n.toNat?)
  | ["E", o, g, t, n] => return .EditDraft (← o.toNat?) (← g.toNat?) (← t.toNat?) (← n.toNat?)
  | ["T", o, g, t, c, n] =>
    return .Rotate (← o.toNat?) (← g.toNat?) (← t.toNat?) (← parseNext c) (← n.toNat?)
  | ["S", o, g, t, n] => return .SaveDraft (← o.toNat?) (← g.toNat?) (← t.toNat?) (← n.toNat?)
  | ["D", o, g, t, n] => return .Redeem (← o.toNat?) (← g.toNat?) (← t.toNat?) (← n.toNat?)
  | _ => none

def parseTrace (line : String) : Option (List TraceOp) :=
  (line.splitOn ",").mapM parseOp

/-- Runs `ops` from an empty table and returns each step's canonical outcome. -/
def runTrace (ops : List TraceOp) : List String :=
  let step := fun (acc : StackTable × Nat × Array String) op =>
    let (t', c', line) := runOp acc.1 acc.2.1 op
    (t', c', acc.2.2.push line)
  (ops.foldl step ([], 0, #[])).2.2.toList

end BotgeCoreLean.Conformance

open BotgeCoreLean.Conformance in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let mut idx : Nat := 0
    for line in runTrace sampleTrace do
      IO.println s!"step {idx}: {line}"
      idx := idx + 1
    return 0
  | ["--traces", path] =>
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      match parseTrace line with
      | some ops => IO.println (";".intercalate (runTrace ops))
      | none =>
        IO.eprintln s!"unreadable trace: {line}"
        return 1
    return 0
  | _ =>
    IO.eprintln "usage: conformance_traces [--traces FILE]"
    return 2
