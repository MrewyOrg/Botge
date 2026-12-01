/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.StackControls

/-!
# Deterministic Conformance Trace Runner

Executes the same 12-step trace as `crates/botge-app/src/tickets/tests.rs` and prints canonical
`step i: ...` lines for comparison in `scripts/proofs/check_core_proofs.py`.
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

end BotgeCoreLean.Conformance

open BotgeCoreLean.Conformance in
def main : IO UInt32 := do
  let mut table : BotgeCoreLean.StackControls.StackTable := []
  let mut counter : Nat := 0
  let mut idx : Nat := 0
  for op in sampleTrace do
    let (t', c', line) := runOp table counter op
    table := t'
    counter := c'
    IO.println s!"step {idx}: {line}"
    idx := idx + 1
  return 0
