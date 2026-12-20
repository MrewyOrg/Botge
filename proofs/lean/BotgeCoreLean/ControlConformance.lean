/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.ControlState

/-!
# Control-Plane Conformance Trace Runner

`control_traces FILE` replays every random trace in `FILE`, one per line, through
`BotgeCoreLean.ControlState` and prints each trace's outcomes joined by `;`. The Rust test
`conformance_random_control_traces_match_lean_specification` in
`crates/botge-control/src/conformance_tests.rs` writes the traces and runs them against a real
`ControlEngine`, `state.json`, `state.chain.json`, and release-policy checks;
`scripts/botge_dev/proofs/core.py` compares the two. Steps are separated by `,` and their fields
by spaces.

| Step | Fields |
| --- | --- |
| `D` (deploy) | service (`0`/`1`), image (`-` or nat), deployOk (`0`/`1`), auditOk (`0`/`1`) |
| `R` (rollback) | service (`0`/`1`), image (`-` or nat), deployOk (`0`/`1`), auditOk (`0`/`1`) |
| `I` (audit init) | (none) |
| `U` (update policy) | trustStoreEmpty (`0`/`1`), legacy (`R`/`A`), asset (`N`/`M`/`V`/`B`) |

Each outcome is followed by the state of services `0` and `1` (current, newest-first history,
`previous_digest`, and sorted unique protected images) and the audit chain length (`none` or
count), so every step compares the entire modeled control state.
-/

namespace BotgeCoreLean.ControlConformance

open BotgeCoreLean.ControlState

/-- One parsed step from a control-plane conformance trace. -/
inductive Op where
  | deploy (service : Nat) (explicit : Option Nat) (deployOk auditOk : Bool)
  | rollback (service : Nat) (explicit : Option Nat) (deployOk auditOk : Bool)
  | auditInit
  | updatePolicy (trustStoreEmpty : Bool) (legacy : LegacyPolicy) (asset : SigAsset)

/-- Format an optional natural number as `-` or its decimal digits. -/
def fmtOptNat : Option Nat → String
  | none => "-"
  | some n => toString n

/-- Join a list of natural numbers with `.`. -/
def fmtNatList (xs : List Nat) : String :=
  ".".intercalate (xs.map toString)

/-- Sort and deduplicate a list of natural numbers for set comparison. -/
def sortUnique (xs : List Nat) : List Nat :=
  let dedup := xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  dedup.mergeSort (fun a b => decide (a ≤ b))

/-- Format one `StepOutcome`. -/
def fmtStepOutcome : StepOutcome → String
  | .ok => "Ok"
  | .denied => "Denied"
  | .deployFailed => "DeployFailed"
  | .auditFailed => "AuditFailed"
  | .alreadyInitialized => "AlreadyInit"

/-- Format one `UpdateDecision`. -/
def fmtUpdateDecision : UpdateDecision → String
  | .accept => "Accept"
  | .rejectMalformedManifest => "RejectMalformed"
  | .rejectMissingSig => "RejectMissing"
  | .rejectInvalidSig => "RejectInvalid"

/-- Format one service's state, previous digest, and sorted unique protected set. -/
def fmtService (sys : SystemState) (service : Nat) : String :=
  let st := lookupService sys.services service
  let prev := fmtOptNat (previousDigestService st)
  let prot := fmtNatList (sortUnique (protectedService st))
  s!"s{service}={fmtOptNat st.current}:{fmtNatList st.history}:p={prev}:P={prot}"

/-- Format the full control-plane state after a step. -/
def fmtSystem (sys : SystemState) : String :=
  let audit := match sys.audit with
    | none => "none"
    | some entries => toString entries.length
  s!"{fmtService sys 0}|{fmtService sys 1}|a={audit}"

/-- Execute one parsed operation on `sys`. -/
def runOp (sys : SystemState) : Op → SystemState × String
  | .deploy s e d a =>
    let (sys', out) := stepDeploy sys s e d a
    (sys', fmtStepOutcome out)
  | .rollback s e d a =>
    let (sys', out) := stepRollback sys s e d a
    (sys', fmtStepOutcome out)
  | .auditInit =>
    let (sys', out) := stepAuditInit sys
    (sys', fmtStepOutcome out)
  | .updatePolicy empty legacy asset =>
    (sys, fmtUpdateDecision (evalUpdatePolicy empty legacy asset))

/-- Parse `-` as `none` or decimal digits as `some n`. -/
def parseOptNat : String → Option (Option Nat)
  | "-" => some none
  | s => s.toNat?.map some

/-- Parse `0` as `false` or `1` as `true`. -/
def parseBool : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

/-- Parse legacy-unsigned policy token (`R` or `A`). -/
def parseLegacy : String → Option LegacyPolicy
  | "R" => some .reject
  | "A" => some .allow
  | _ => none

/-- Parse signature-asset token (`N`, `M`, `V`, or `B`). -/
def parseAsset : String → Option SigAsset
  | "N" => some .absent
  | "M" => some .malformedDigest
  | "V" => some .validSig
  | "B" => some .invalidOrRevokedSig
  | _ => none

/-- Parse one space-separated step. -/
def parseOp (step : String) : Option Op := do
  match step.splitOn " " with
  | ["D", s, img, d, a] =>
    return .deploy (← s.toNat?) (← parseOptNat img) (← parseBool d) (← parseBool a)
  | ["R", s, img, d, a] =>
    return .rollback (← s.toNat?) (← parseOptNat img) (← parseBool d) (← parseBool a)
  | ["I"] => return .auditInit
  | ["U", e, l, a] =>
    return .updatePolicy (← parseBool e) (← parseLegacy l) (← parseAsset a)
  | _ => none

/-- Replay a full trace from `SystemState.empty 3`. -/
def runTrace (ops : List Op) : List String :=
  let step := fun (acc : SystemState × Array String) op =>
    let (sys', out) := runOp acc.1 op
    (sys', acc.2.push s!"{out}|{fmtSystem sys'}")
  (ops.foldl step (SystemState.empty 3, #[])).2.toList

end BotgeCoreLean.ControlConformance

open BotgeCoreLean.ControlConformance in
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
    IO.eprintln "usage: control_traces FILE"
    return 2
