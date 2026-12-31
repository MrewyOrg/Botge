/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.GuessProtocol

/-!
# Multiplayer Guess Conformance Trace Runner

`guess_traces` replays deterministic sample traces and prints `RANDOM-GUESS: <trace> => <outcomes>`
lines. `guess_traces FILE` (or `guess_traces --traces FILE`) replays every trace in `FILE`, one
per line, through `BotgeCoreLean.GuessProtocol` and prints each trace's outcomes joined by `;`.
Steps are separated by `,` and their fields by spaces.

| Step | Fields |
| --- | --- |
| `JS` (join start) | room |
| `JF` (join failed) | msg |
| `JA` (join accept) | room |
| `ST` (recv state) | gen, phase (`L`/`O`/`Y`/`R`/`V`/`F`), hint (`-`/nat), players (`-`/pairs) |
| `WR` (recv wrong) | gen |
| `ER` (recv error) | gen, msg |
| `ED` (edit draft) | typedLen |
| `SG` (submit guess) | (none) |
| `LV` (leave) | (none) |
| `DC` (disconnect) | reason |
| `RT` (retry timer) | (none) |
-/

namespace BotgeCoreLean.GuessConformance

open BotgeCoreLean.GuessProtocol

inductive Op where
  | joinStart (room : Nat)
  | joinFailed (msg : Nat)
  | joinAccept (room : Nat)
  | recvState (gen : Nat) (st : GameState)
  | recvWrong (gen : Nat)
  | recvError (gen msg : Nat)
  | editDraft (typedLen : Nat)
  | submitGuess
  | leave
  | disconnect (reason : Nat)
  | retryTimer

def fmtBool (b : Bool) : String :=
  if b then "1" else "0"

def fmtOptNat : Option Nat → String
  | none => "-"
  | some n => toString n

def fmtPhase : Phase → String
  | .lobby => "L"
  | .loading => "O"
  | .ready => "Y"
  | .round => "R"
  | .reveal => "V"
  | .final => "F"

def fmtOptPhase : Option GameState → String
  | none => "-"
  | some s => fmtPhase s.phase

def fmtMatchResult : Option GameState → String
  | none => "-"
  | some s =>
    match matchResult s with
    | none => "-"
    | some .nobodyScored => "N"
    | some .tie => "T"
    | some (.won p) => s!"W{p}"

def fmtRank1 : Option GameState → String
  | none => "-"
  | some s => fmtOptNat (rankOf s.players 1)

def fmtState (c : ClientGuessState) : String :=
  let ip := fmtBool (isPlaying c.state)
  let lc := fmtBool (needsLeaveConfirmation c)
  let mr := fmtMatchResult c.state
  let rk := fmtRank1 c.state
  s!"g={c.generation}:c={fmtBool c.connected}:r={fmtOptNat c.room}:p={fmtOptPhase c.state}:" ++
    s!"d={c.draftLen}:w={fmtBool c.wasWrong}:n={fmtOptNat c.notice}:k={c.reconnectStep}:" ++
    s!"ip={ip}:lc={lc}:mr={mr}:rk={rk}"

def runOp (c : ClientGuessState) : Op → ClientGuessState × String
  | .joinStart room => (joinStart c room, "Joining")
  | .joinFailed msg =>
    let (c', d) := joinFailed c msg
    (c', s!"Failed({fmtOptNat d})")
  | .joinAccept room => (joinAccept c room, "Joined")
  | .recvState gen st => (recvState c gen st, "State")
  | .recvWrong gen => (recvWrong c gen, "Wrong")
  | .recvError gen msg => (recvError c gen msg, "Error")
  | .editDraft len => (editDraft c len, "Draft")
  | .submitGuess =>
    let (c', sent) := submitGuess c
    match sent with
    | some len => (c', s!"Sent({len})")
    | none => (c', "Blocked")
  | .leave => (leave c, "Left")
  | .disconnect reason =>
    let (c', d) := disconnect c reason
    match d with
    | some delay => (c', s!"Retry({delay})")
    | none => (c', "Manual")
  | .retryTimer =>
    let (c', ok) := retryTimer c
    (c', if ok then "Retrying" else "Noop")

def parseOptNat : String → Option (Option Nat)
  | "-" => some none
  | s => s.toNat?.map some

def parsePhase : String → Option Phase
  | "L" => some .lobby
  | "O" => some .loading
  | "Y" => some .ready
  | "R" => some .round
  | "V" => some .reveal
  | "F" => some .final
  | _ => none

def parsePlayerPair (tok : String) : Option (Nat × Nat) := do
  match tok.splitOn ":" with
  | [pid, sc] => return (← pid.toNat?, ← sc.toNat?)
  | _ => none

def parsePlayers : String → Option (List (Nat × Nat))
  | "-" => some []
  | raw => (raw.splitOn ".").mapM parsePlayerPair

def mkGameState (ph : Phase) (hintLen : Option Nat) (players : List (Nat × Nat)) : GameState :=
  { phase := ph
    round := 1
    rounds := 3
    roundMs := 15000
    image := some 1
    remainingMs := some 15000
    hintLen := hintLen
    answer := none
    winner := none
    points := none
    players := players
    guesses := []
    notice := none }

def parseOp (step : String) : Option Op := do
  match step.splitOn " " with
  | ["JS", room] => return .joinStart (← room.toNat?)
  | ["JF", msg] => return .joinFailed (← msg.toNat?)
  | ["JA", room] => return .joinAccept (← room.toNat?)
  | ["ST", gen, ph, hint, pl] =>
    let g ← gen.toNat?
    let p ← parsePhase ph
    let h ← parseOptNat hint
    let players ← parsePlayers pl
    return .recvState g (mkGameState p h players)
  | ["WR", gen] => return .recvWrong (← gen.toNat?)
  | ["ER", gen, msg] => return .recvError (← gen.toNat?) (← msg.toNat?)
  | ["ED", len] => return .editDraft (← len.toNat?)
  | ["SG"] => return .submitGuess
  | ["LV"] => return .leave
  | ["DC", reason] => return .disconnect (← reason.toNat?)
  | ["RT"] => return .retryTimer
  | _ => none

def parseTrace (line : String) : Option (List Op) :=
  (line.splitOn ",").mapM parseOp

def runTrace (ops : List Op) : List String :=
  let step := fun (acc : ClientGuessState × Array String) op =>
    let (c', out) := runOp acc.1 op
    (c', acc.2.push s!"{out}|{fmtState c'}")
  (ops.foldl step (ClientGuessState.empty 3, #[])).2.toList

def sampleTraceStrings : List String := [
  "JS 10,JA 10,ST 1 L - 1:0.2:0,WR 1,ST 1 R 5 1:0.2:0,ED 9,WR 1,SG,ST 1 F - 1:30.2:10,LV",
  "JS 10,JF 42,JS 11,JA 11,ST 3 R 4 1:10.2:10,DC 99,RT,DC 99,RT,DC 99,RT,DC 99",
  "JS 12,JA 12,ST 1 R 6 1:20.2:20,ST 0 F - 1:50,WR 0,ER 0 77,ST 1 F - 1:20.2:20,ER 1 88",
  "JS 13,JA 13,ST 1 F - 1:0.2:0,ST 1 F - -"
]

end BotgeCoreLean.GuessConformance

open BotgeCoreLean.GuessConformance in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for line in sampleTraceStrings do
      match parseTrace line with
      | some ops =>
        let outcomes := ";".intercalate (runTrace ops)
        IO.println s!"RANDOM-GUESS: {line} => {outcomes}"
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
    IO.eprintln "usage: guess_traces [[--traces] FILE]"
    return 2
