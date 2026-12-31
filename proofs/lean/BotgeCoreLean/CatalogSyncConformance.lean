/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.CatalogSync

/-!
# Live Catalog Sync Conformance Trace Runner

`catalog_sync_traces` replays deterministic sample traces and prints
`RANDOM-CATALOG-SYNC: <trace> => <outcomes>` lines. `catalog_sync_traces FILE` (or
`catalog_sync_traces --traces FILE`) replays every trace in `FILE`, one per line, through
`BotgeCoreLean.CatalogSync` and prints each trace's outcomes joined by `;`.
Steps are separated by `,` and their fields by spaces.

| Step | Fields |
| --- | --- |
| `SG` (select guild) | guild |
| `SW` (start watch) | (none) |
| `TR` (ticket rejected) | (none) |
| `WA` (watch accepted) | (none) |
| `WC` (watch changed) | (none) |
| `WD` (watch disconnected) | (none) |
| `WT` (watch backoff tick) | (none) |
| `WS` (stop watch) | (none) |
| `CF` (catalog fetch complete) | epoch |
| `TS` (toggle select) | id |
| `AB` (apply batch result) | `-` or `.`-separated `id:0\|1` |
| `ES` (edit settings) | (none) |
| `SD` (save or discard) | `1` (proceed) or `0` (discard) |
-/

namespace BotgeCoreLean.CatalogSyncConformance

open BotgeCoreLean.CatalogSync

inductive Op where
  | selectGuild (guild : Nat)
  | startWatch
  | watchTicketRejected
  | watchAccepted
  | watchChanged
  | watchDisconnected
  | watchBackoffTick
  | stopWatch
  | catalogFetchComplete (epoch : Nat)
  | toggleSelect (id : Nat)
  | applyBatchResult (results : List (Nat × Bool))
  | editSettings
  | saveOrDiscardSettings (proceedPending : Bool)

def fmtBool (b : Bool) : String :=
  if b then "1" else "0"

def fmtOptNat : Option Nat → String
  | none => "-"
  | some n => toString n

def fmtWatchPhase : WatchPhase → String
  | .idle => "I"
  | .connecting => "C"
  | .live => "L"
  | .disconnected a => s!"D{a}"
  | .stopped => "S"

def fmtNatList (xs : List Nat) : String :=
  ".".intercalate (xs.map toString)

def fmtState (s : SyncState) : String :=
  s!"w={fmtWatchPhase s.watch}:a={s.reconnectAttempt}:cb={fmtBool s.connectedBefore}:" ++
    s!"nr={fmtBool s.needsRefresh}:ce={s.catalogEpoch}:le={fmtOptNat s.loadedEpoch}:" ++
    s!"g={fmtOptNat s.guild}:sel={fmtNatList s.selected}:" ++
    s!"dy={fmtBool s.dirty}:pn={fmtOptNat s.pendingNav}"

def runOp (s : SyncState) : Op → SyncState × String
  | .selectGuild g =>
    let out := if s.dirty then "Deferred" else "Selected"
    (selectGuild s g, out)
  | .startWatch => (startWatch s, "Start")
  | .watchTicketRejected => (watchTicketRejected s, "Rejected")
  | .watchAccepted => (watchAccepted s, "Accepted")
  | .watchChanged => (watchChanged s, "Changed")
  | .watchDisconnected =>
    let s' := watchDisconnected s
    (s', s!"Disc({fmtOptNat (scheduledWatchRetry s')})")
  | .watchBackoffTick => (watchBackoffTick s, "Tick")
  | .stopWatch => (stopWatch s, "Stopped")
  | .catalogFetchComplete epoch =>
    let out := if epoch == s.catalogEpoch then "Applied" else "Stale"
    (catalogFetchComplete s epoch, out)
  | .toggleSelect id => (toggleSelect s id, "Toggled")
  | .applyBatchResult res => (applyBatchResult s res, "Batch")
  | .editSettings => (editSettings s, "Edited")
  | .saveOrDiscardSettings proceed =>
    (saveOrDiscardSettings s proceed, if proceed then "Proceeded" else "Discarded")

def parseBoolFlag : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def parseBatchItem (tok : String) : Option (Nat × Bool) := do
  match tok.splitOn ":" with
  | [idStr, okStr] => return (← idStr.toNat?, ← parseBoolFlag okStr)
  | _ => none

def parseBatch : String → Option (List (Nat × Bool))
  | "-" => some []
  | raw => (raw.splitOn ".").mapM parseBatchItem

def parseOp (step : String) : Option Op := do
  match step.splitOn " " with
  | ["SG", g] => return .selectGuild (← g.toNat?)
  | ["SW"] => return .startWatch
  | ["TR"] => return .watchTicketRejected
  | ["WA"] => return .watchAccepted
  | ["WC"] => return .watchChanged
  | ["WD"] => return .watchDisconnected
  | ["WT"] => return .watchBackoffTick
  | ["WS"] => return .stopWatch
  | ["CF", e] => return .catalogFetchComplete (← e.toNat?)
  | ["TS", id] => return .toggleSelect (← id.toNat?)
  | ["AB", res] => return .applyBatchResult (← parseBatch res)
  | ["ES"] => return .editSettings
  | ["SD", p] => return .saveOrDiscardSettings (← parseBoolFlag p)
  | _ => none

def parseTrace (line : String) : Option (List Op) :=
  (line.splitOn ",").mapM parseOp

def runTrace (ops : List Op) : List String :=
  let step := fun (acc : SyncState × Array String) op =>
    let (s', out) := runOp acc.1 op
    (s', acc.2.push s!"{out}|{fmtState s'}")
  (ops.foldl step (SyncState.empty, #[])).2.toList

def sampleTraceStrings : List String := [
  "SG 10,SW,WA,WC,CF 1,WD,WT,WD,WT,WD,WT,WD,WT,WD,WT,WD,WT,WD,WT,WA,CF 0,CF 1",
  "SG 10,SW,TR,WD,WT,SG 20,SW,WA,TS 1,TS 2,TS 3,TS 2,AB 1:1.3:0",
  "SG 10,TS 1,TS 2,TS 3,TS 4,TS 5,TS 6,TS 7,TS 8,TS 9,TS 10,TS 11,TS 12,TS 13,ES,SG 20,SD 1",
  "SG 10,ES,SG 20,SD 0"
]

end BotgeCoreLean.CatalogSyncConformance

open BotgeCoreLean.CatalogSyncConformance in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for line in sampleTraceStrings do
      match parseTrace line with
      | some ops =>
        let outcomes := ";".intercalate (runTrace ops)
        IO.println s!"RANDOM-CATALOG-SYNC: {line} => {outcomes}"
      | none =>
        IO.eprintln s!"unreadable sample trace: {line}"
        return 1
    return 0
  | [path] | ["--traces", path] =>
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      match parseTrace line with
      | some ops => IO.println (";".intercalate (runTrace ops))
      | none =>
        IO.eprintln s!"unreadable trace: {line}"
        return 1
    return 0
  | _ =>
    IO.eprintln "usage: catalog_sync_traces [[--traces] FILE]"
    return 2
