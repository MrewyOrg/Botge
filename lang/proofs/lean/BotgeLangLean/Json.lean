/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Normalize
import BotgeLangLean.Parser
import BotgeLangLean.Budget

/-!
# Total JSON Codec for the Compiler Binary

Implements a self-contained, fuel-bounded JSON request parser for
`{"source": "...", "overlays": ["..."]}` (including RFC 8259 control-character
escaping and UTF-16 surrogate pair decoding) and canonical JSON encoder for
[`RenderPlan`] and [`CompileError`].
-/

namespace BotgeLangLean

private def hexLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

private def escapeJsonChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
      if c.toNat < 32 then
        let hi := hexLower (c.toNat / 16)
        let lo := hexLower (c.toNat % 16)
        "\\u00" ++ String.ofList [hi, lo]
      else
        String.singleton c

/-- Encode a JSON string literal with standard escapes. -/
def jsonString (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeJsonChar) ++ "\""

private def encodeDihedral (d : Dihedral) : String :=
  s!"\{\"rot\":{d.rot.val},\"flip\":{if d.flip then "true" else "false"}}"

private def encodeTemporal : TemporalTransform → String
  | .frozen num den =>
      s!"\{\"kind\":\"frozen\",\"num\":{num},\"den\":{den}}"
  | .playing sn sd rev loops =>
      let revStr := if rev then "true" else "false"
      s!"\{\"kind\":\"playing\",\"speed_num\":{sn},\"speed_den\":{sd},\
\"reversed\":{revStr},\"loops\":{loops}}"

private def encodeRgb (c : Rgb) : String :=
  s!"\{\"r\":{c.r},\"g\":{c.g},\"b\":{c.b}}"

private def encodeColor (c : ColorTransform) : String :=
  let invStr := if c.invert then "true" else "false"
  let grayStr := if c.grayscale then "true" else "false"
  let tintStr := match c.tint with | some rgb => encodeRgb rgb | none => "null"
  s!"\{\"invert\":{invStr},\"grayscale\":{grayStr},\"hue_deg\":{c.hueDeg},\
\"tint\":{tintStr},\"opacity_bps\":{c.opacityBps}}"

private def encodeTransform (t : CanonicalTransform) : String :=
  s!"\{\"dihedral\":{encodeDihedral t.dihedral},\"temporal\":{encodeTemporal t.temporal},\
\"color\":{encodeColor t.color}}"

private def encodeItem (item : CompiledItem) : String :=
  let ovStr := if item.overlay then "true" else "false"
  s!"\{\"token\":{jsonString item.token},\"overlay\":{ovStr},\
\"transform\":{encodeTransform item.transform}}"

private def encodeArray (elems : List String) : String :=
  "[" ++ String.intercalate "," elems ++ "]"

/-- Encode a compiled [`RenderPlan`] as canonical JSON. -/
def encodePlan (plan : RenderPlan) : String :=
  let itemsJson := encodeArray (plan.items.map encodeItem)
  let colsJson := encodeArray (plan.columns.map (fun col => encodeArray (col.map encodeItem)))
  s!"\{\"items\":{itemsJson},\"columns\":{colsJson}}"

/-- Encode a compiler response (`ok: true` or `ok: false`). -/
def encodeResponse : Except CompileError RenderPlan → String
  | .ok plan => s!"\{\"ok\":true,\"plan\":{encodePlan plan}}"
  | .error err =>
      s!"\{\"ok\":false,\"error\":\{\"code\":{jsonString err.code},\
\"message\":{jsonString err.message}}}"

/-- Decoded request payload from Rust. -/
structure CompileRequest where
  /-- BotgeLang source expression. -/
  source : String
  /-- Tokens whose catalog `overlay` flag is true. -/
  overlays : List String
  deriving DecidableEq, Repr, Inhabited

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs : List Char → List Char
  | [] => []
  | c :: rest => if isWs c then skipWs rest else c :: rest

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex4 (a b c d : Char) : Option Nat :=
  match hexDigit a, hexDigit b, hexDigit c, hexDigit d with
  | some da, some db, some dc, some dd =>
      some (((da * 16 + db) * 16 + dc) * 16 + dd)
  | _, _, _, _ => none

private def parseJsonStringAux : Nat → List Char → String → Option (String × List Char)
  | 0, _, _ => none
  | _, [], _ => none
  | _ + 1, '"' :: rest, acc => some (acc, rest)
  | fuel + 1, '\\' :: rest, acc =>
      match rest with
      | '"' :: tail => parseJsonStringAux fuel tail (acc.push '"')
      | '\\' :: tail => parseJsonStringAux fuel tail (acc.push '\\')
      | '/' :: tail => parseJsonStringAux fuel tail (acc.push '/')
      | 'n' :: tail => parseJsonStringAux fuel tail (acc.push '\n')
      | 'r' :: tail => parseJsonStringAux fuel tail (acc.push '\r')
      | 't' :: tail => parseJsonStringAux fuel tail (acc.push '\t')
      | 'b' :: tail => parseJsonStringAux fuel tail (acc.push '\x08')
      | 'f' :: tail => parseJsonStringAux fuel tail (acc.push '\x0c')
      | 'u' :: a :: b :: c :: d :: tail =>
          match parseHex4 a b c d with
          | some code =>
              if 0xD800 ≤ code && code ≤ 0xDBFF then
                match tail with
                | '\\' :: 'u' :: e :: f :: g :: h :: tail2 =>
                    match parseHex4 e f g h with
                    | some lo =>
                        if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                          let combined := 0x10000 + (code - 0xD800) * 1024 + (lo - 0xDC00)
                          parseJsonStringAux fuel tail2 (acc.push (Char.ofNat combined))
                        else none
                    | none => none
                | _ => none
              else if 0xDC00 ≤ code && code ≤ 0xDFFF then
                none
              else
                parseJsonStringAux fuel tail (acc.push (Char.ofNat code))
          | none => none
      | _ => none
  | fuel + 1, c :: rest, acc =>
      if c.toNat < 32 then none else parseJsonStringAux fuel rest (acc.push c)

private def parseJsonString (cs : List Char) : Option (String × List Char) :=
  match skipWs cs with
  | '"' :: rest => parseJsonStringAux (rest.length + 1) rest ""
  | _ => none

private def parseStringArrayAux :
    Nat → List Char → List String → Option (List String × List Char)
  | 0, _, _ => none
  | fuel + 1, cs, revAcc => do
      let (s, rest) ← parseJsonString cs
      let next := skipWs rest
      match next with
      | ',' :: tail => parseStringArrayAux fuel tail (s :: revAcc)
      | ']' :: tail => some ((s :: revAcc).reverse, tail)
      | _ => none

private def parseStringArray (cs : List Char) : Option (List String × List Char) :=
  match skipWs cs with
  | '[' :: rest =>
      match skipWs rest with
      | ']' :: tail => some ([], tail)
      | cs1 => parseStringArrayAux (cs1.length + 1) cs1 []
  | _ => none

private def parseFieldsAux :
    Nat → List Char → Option String → Option (List String) → Option CompileRequest
  | 0, _, _, _ => none
  | fuel + 1, cs, src, ovs => do
      let (key, rest) ← parseJsonString cs
      match skipWs rest with
      | ':' :: valStart =>
          if key == "source" then
            let (s, afterVal) ← parseJsonString valStart
            finishOrNext fuel afterVal (some s) ovs
          else if key == "overlays" then
            let (xs, afterVal) ← parseStringArray valStart
            finishOrNext fuel afterVal src (some xs)
          else
            none
      | _ => none
where
  finishOrNext (fuel : Nat) (cs : List Char) (src : Option String)
      (ovs : Option (List String)) : Option CompileRequest :=
    match skipWs cs with
    | ',' :: tail => parseFieldsAux fuel tail src ovs
    | '}' :: tail =>
        if (skipWs tail).isEmpty then
          match src, ovs with
          | some s, some xs => some ⟨s, xs⟩
          | some s, none => some ⟨s, []⟩
          | _, _ => none
        else
          none
    | _ => none

/-- Decode a JSON compile request `{"source": "...", "overlays": [...]}`. -/
def decodeRequest (input : String) : Option CompileRequest :=
  let cs := skipWs input.toList
  match cs with
  | '{' :: rest =>
      match skipWs rest with
      | '}' :: _ => none
      | fields => parseFieldsAux (fields.length + 1) fields none none
  | _ => none

/-- Full end-to-end pure compilation from request payload to response. -/
def compileRequest (req : CompileRequest) : Except CompileError RenderPlan := do
  let prog ← parseProgram req.source
  compileProgram prog (fun tok => req.overlays.contains tok)

theorem compileRequest_budget_sound {req : CompileRequest} {plan : RenderPlan}
    (h : compileRequest req = .ok plan) : plan.BudgetSound := by
  unfold compileRequest at h
  cases hp : parseProgram req.source with
  | error err => simp [hp, bind, Except.bind] at h
  | ok prog =>
    simp [hp, bind, Except.bind] at h
    exact compileProgram_budget_sound h

end BotgeLangLean
