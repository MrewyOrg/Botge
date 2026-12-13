/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Json

/-!
# BotgeLang Native Compiler Binary (`botge_lang`)

Supports:
* `--version`: print version banner;
* `--compile`: read one JSON request on stdin and print the JSON `RenderPlan` or error;
* `--self-test`: execute built-in compiler regression checks.
-/

open BotgeLangLean

private def expectOkPlan (src : String) (ovs : List String) : IO (Option RenderPlan) := do
  match compileRequest ⟨src, ovs⟩ with
  | .ok plan => return some plan
  | .error err =>
      IO.eprintln s!"self-test failed: expected ok for '{src}', got {err.code}"
      return none

private def expectErr (src : String) : IO Bool := do
  match compileRequest ⟨src, []⟩ with
  | .error _ => return true
  | .ok _ =>
      IO.eprintln s!"self-test failed: expected error for '{src}'"
      return false

private def runSelfTest : IO UInt32 := do
  for src in ["", "speed(KEKW, 16)", "unknown(KEKW)", "speed(KEKW, 10000000001/10000000000)"] do
    unless ← expectErr src do return 1
  let some _ ← expectOkPlan "KEKW catJam Pog" ["catJam"] | return 1
  let some _ ← expectOkPlan "rotate(KEKW, 90) speed(catJam, 2x) flipH(Pog)" ["catJam"]
    | return 1
  let some _ ← expectOkPlan "hue(grayscale(Pog), -90)" [] | return 1
  let some emoticon ← expectOkPlan ":) (>_<) o) flipH(\":)\")" [] | return 1
  if emoticon.items.length != 4 then
    IO.eprintln "self-test failed: emoticon stack length mismatch"
    return 1
  let some fused ← expectOkPlan "rotate(rotate(KEKW, 90), 270)" [] | return 1
  match fused.items with
  | [item] =>
      if item.transform.dihedral != Dihedral.id then
        IO.eprintln "self-test failed: rotate(90)+rotate(270) did not fuse to identity"
        return 1
  | _ => return 1
  let some revFreeze ← expectOkPlan "freeze(reverse(KEKW), 0.25)" [] | return 1
  match revFreeze.items with
  | [item] =>
      if item.transform.temporal != .frozen 3 4 then
        IO.eprintln "self-test failed: freeze(reverse(KEKW), 0.25) did not flip to 3/4"
        return 1
  | _ => return 1
  let ctrlEscaped := jsonString "a\x07b"
  if ctrlEscaped != "\"a\\u0007b\"" then
    IO.eprintln s!"self-test failed: control char escape got {ctrlEscaped}"
    return 1
  IO.println "botge_lang self-test: 12 cases passed."
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
      IO.println "botge_lang 8.0.0-phase1"
      return 0
  | ["--self-test"] =>
      runSelfTest
  | ["--compile"] =>
      let stdin ← IO.getStdin
      let raw ← stdin.readToEnd
      match decodeRequest raw with
      | none =>
          let err : CompileError :=
            ⟨"invalid_request", "Malformed JSON compiler request."⟩
          IO.println (encodeResponse (.error err))
          return 1
      | some req =>
          let result := compileRequest req
          IO.println (encodeResponse result)
          return 0
  | _ =>
      IO.eprintln "Usage: botge_lang [--version | --compile | --self-test]"
      return 2
