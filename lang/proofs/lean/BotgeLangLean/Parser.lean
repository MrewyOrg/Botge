/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Syntax

/-!
# Total Lexer and Recursive-Descent Parser

Parses space-separated single-emote expressions with nested modifiers
(`rotate`, `flipH`, `flipV`, `speed`, `reverse`, `freeze`, `loop`,
`invert`, `grayscale`, `hue`, `tint`, `opacity`) using bounded depth
(`MAX_NESTING_DEPTH = 32`) for guaranteed termination.

Plain top-level emoticons containing punctuation such as `:)`, `:(`,
`o)`, or `(>_<)` parse as unmodified emote tokens whenever the token does
not begin with an ASCII operator call `ident(`. Inside operator arguments,
double-quoted strings (`":)"`) allow passing punctuation-heavy tokens.
-/

namespace BotgeLangLean

/-- Maximum nested operator depth per emote expression. -/
def MAX_NESTING_DEPTH : Nat := 32

private def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def isDelimChar (c : Char) : Bool :=
  isSpaceChar c || c == '(' || c == ')' || c == ','

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def skipSpaces : List Char → List Char
  | [] => []
  | c :: rest => if isSpaceChar c then skipSpaces rest else c :: rest

private def takeUntilSpace : List Char → String → String × List Char
  | [], acc => (acc, [])
  | c :: rest, acc =>
      if isSpaceChar c then (acc, c :: rest)
      else takeUntilSpace rest (acc.push c)

private def takeWord : List Char → String → String × List Char
  | [], acc => (acc, [])
  | c :: rest, acc =>
      if isDelimChar c then (acc, c :: rest)
      else takeWord rest (acc.push c)

private def takeAsciiOpAux : List Char → String → Option (String × List Char)
  | '(' :: rest, acc => if acc.isEmpty then none else some (acc, rest)
  | c :: rest, acc =>
      if isAsciiAlpha c then takeAsciiOpAux rest (acc.push c) else none
  | [], _ => none

private def startsOpCall (cs : List Char) : Option (String × List Char) :=
  takeAsciiOpAux cs ""

private def parseQuotedTokenAux : List Char → String → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => if acc.isEmpty then none else some (acc, rest)
  | '\\' :: '"' :: rest, acc => parseQuotedTokenAux rest (acc.push '"')
  | '\\' :: '\\' :: rest, acc => parseQuotedTokenAux rest (acc.push '\\')
  | '\\' :: _ :: _, _ => none
  | c :: rest, acc =>
      if c.toNat < 32 then none else parseQuotedTokenAux rest (acc.push c)

private def parseDigitsNat (s : String) : Option Nat :=
  if s.isEmpty || s.length > 9 then none
  else
    s.toList.foldl
      (fun acc c =>
        match acc with
        | none => none
        | some n =>
            if '0' ≤ c && c ≤ '9' then some (n * 10 + (c.toNat - '0'.toNat))
            else none)
      (some 0)

private def parseSignedInt (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | '-' :: rest =>
      match parseDigitsNat (String.ofList rest) with
      | some n => some (-Int.ofNat n)
      | none => none
  | '+' :: rest =>
      match parseDigitsNat (String.ofList rest) with
      | some n => some (Int.ofNat n)
      | none => none
  | _ =>
      match parseDigitsNat s with
      | some n => some (Int.ofNat n)
      | none => none

private def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

private def parseDecimalOrRatio (raw : String) (allowPct allowX : Bool) :
    Option (Nat × Nat) :=
  let s :=
    if allowX && raw.endsWith "x" then (raw.dropEnd 1).toString
    else if allowX && raw.endsWith "X" then (raw.dropEnd 1).toString
    else raw
  if allowPct && s.endsWith "%" then
    match parseDigitsNat (s.dropEnd 1).toString with
    | some n => some (n, 100)
    | none => none
  else
    match s.splitOn "/" with
    | [a, b] =>
        match parseDigitsNat a, parseDigitsNat b with
        | some na, some nb => if nb == 0 then none else some (na, nb)
        | _, _ => none
    | [single] =>
        match single.splitOn "." with
        | [whole] =>
            match parseDigitsNat whole with
            | some n => some (n, 1)
            | none => none
        | [whole, frac] =>
            if frac.isEmpty || frac.length > 4 then none
            else
              match parseDigitsNat whole, parseDigitsNat frac with
              | some w, some f =>
                  let scale := pow10 frac.length
                  some (w * scale + f, scale)
              | _, _ => none
        | _ => none
    | _ => none

private def parseOpacityBps (raw : String) : Option Nat :=
  if raw.endsWith "%" then
    match parseDigitsNat (raw.dropEnd 1).toString with
    | some pct => if pct ≤ 100 then some (pct * 100) else none
    | none => none
  else
    match raw.splitOn "." with
    | [whole] =>
        match parseDigitsNat whole with
        | some 0 => some 0
        | some 1 => some 10000
        | _ => none
    | [whole, frac] =>
        if frac.isEmpty || frac.length > 4 then none
        else
          match parseDigitsNat whole, parseDigitsNat frac with
          | some w, some f =>
              let scale := pow10 (4 - frac.length)
              let bps := w * 10000 + f * scale
              if bps ≤ 10000 then some bps else none
          | _, _ => none
    | _ => none

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexByte (a b : Char) : Option Nat :=
  match hexVal a, hexVal b with
  | some hi, some lo => some (hi * 16 + lo)
  | _, _ => none

private def parseHexRgb (raw : String) : Option Rgb :=
  let chars := raw.toList
  let body := match chars with | '#' :: rest => rest | _ => chars
  match body with
  | [r1, r2, g1, g2, b1, b2] =>
      match parseHexByte r1 r2, parseHexByte g1 g2, parseHexByte b1 b2 with
      | some r, some g, some b => some ⟨r, g, b⟩
      | _, _, _ => none
  | _ => none

private def parseAngle (raw : String) : Option RotateAngle :=
  if raw == "90" then some .deg90
  else if raw == "180" then some .deg180
  else if raw == "270" then some .deg270
  else none

private def expectChar (target : Char) : List Char → Option (List Char)
  | c :: rest => if c == target then some rest else none
  | [] => none

private def parseSecondWord (cs : List Char) : Except CompileError (String × List Char) :=
  let cs1 := skipSpaces cs
  match expectChar ',' cs1 with
  | none => .error ⟨"syntax_error", "Expected ',' before operator argument."⟩
  | some cs2 =>
      let cs3 := skipSpaces cs2
      let (arg, cs4) := takeWord cs3 ""
      if arg.isEmpty then
        .error ⟨"syntax_error", "Expected an argument after ','."⟩
      else
        let cs5 := skipSpaces cs4
        match expectChar ')' cs5 with
        | none => .error ⟨"syntax_error", "Expected ')' after operator argument."⟩
        | some cs6 => .ok (arg, cs6)

private def closeUnary (cs : List Char) : Except CompileError (List Char) :=
  let cs1 := skipSpaces cs
  match expectChar ')' cs1 with
  | none => .error ⟨"syntax_error", "Expected ')' after operator argument."⟩
  | some cs2 => .ok cs2

private def applyOp (op : String) (inner : EmoteExpr) (afterInner : List Char) :
    Except CompileError (EmoteExpr × List Char) := do
  if op == "flipH" then
    let rest ← closeUnary afterInner
    .ok (.flipH inner, rest)
  else if op == "flipV" then
    let rest ← closeUnary afterInner
    .ok (.flipV inner, rest)
  else if op == "reverse" then
    let rest ← closeUnary afterInner
    .ok (.reverse inner, rest)
  else if op == "invert" then
    let rest ← closeUnary afterInner
    .ok (.invert inner, rest)
  else if op == "grayscale" then
    let rest ← closeUnary afterInner
    .ok (.grayscale inner, rest)
  else if op == "rotate" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseAngle arg with
    | some angle => .ok (.rotate inner angle, rest)
    | none => .error ⟨"invalid_angle", "Rotation angle must be 90, 180, or 270."⟩
  else if op == "speed" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseDecimalOrRatio arg false true with
    | some (n, d) => .ok (.speed inner n d, rest)
    | none => .error ⟨"invalid_speed", "Speed factor must be a positive number or ratio."⟩
  else if op == "freeze" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseDecimalOrRatio arg true false with
    | some (n, d) => .ok (.freeze inner n d, rest)
    | none => .error ⟨"invalid_freeze", "Freeze position must be in [0, 1] or 0%..100%."⟩
  else if op == "loop" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseDigitsNat arg with
    | some n => .ok (.loop inner n, rest)
    | none => .error ⟨"invalid_loop", "Loop count must be an integer between 1 and 8."⟩
  else if op == "hue" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseSignedInt arg with
    | some deg => .ok (.hue inner deg, rest)
    | none => .error ⟨"invalid_hue", "Hue shift must be an integer degree value."⟩
  else if op == "tint" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseHexRgb arg with
    | some rgb => .ok (.tint inner rgb, rest)
    | none => .error ⟨"invalid_tint", "Tint color must be a 6-digit hex RGB like #ff4488."⟩
  else if op == "opacity" then
    let (arg, rest) ← parseSecondWord afterInner
    match parseOpacityBps arg with
    | some bps => .ok (.opacity inner bps, rest)
    | none => .error ⟨"invalid_opacity", "Opacity must be between 0 and 1 (or 0%..100%)."⟩
  else
    .error ⟨"unknown_operator", s!"Unknown operator '{op}'."⟩

private def parseArgExprAux : Nat → List Char → Except CompileError (EmoteExpr × List Char)
  | 0, _ => .error ⟨"nesting_too_deep", "Expression nesting exceeds parser limit."⟩
  | fuel + 1, cs => do
      let cs0 := skipSpaces cs
      match cs0 with
      | [] => .error ⟨"syntax_error", "Unexpected end of expression."⟩
      | '"' :: rest =>
          match parseQuotedTokenAux rest "" with
          | some (tok, after) => .ok (.emote tok, after)
          | none => .error ⟨"syntax_error", "Invalid quoted emote token."⟩
      | c :: _ =>
          if c == '(' || c == ')' || c == ',' then
            .error ⟨"syntax_error", "Unexpected delimiter where an emote or operator was expected."⟩
          else
            match startsOpCall cs0 with
            | some (op, inside) =>
                let (inner, afterInner) ← parseArgExprAux fuel inside
                applyOp op inner afterInner
            | none =>
                let (word, afterWord) := takeWord cs0 ""
                .ok (.emote word, afterWord)

private def parseTopExpr (cs : List Char) : Except CompileError (EmoteExpr × List Char) :=
  let cs0 := skipSpaces cs
  match startsOpCall cs0 with
  | some (op, inside) => do
      let (inner, afterInner) ← parseArgExprAux MAX_NESTING_DEPTH inside
      applyOp op inner afterInner
  | none =>
      let (tok, rest) := takeUntilSpace cs0 ""
      if tok.isEmpty then
        .error ⟨"syntax_error", "Unexpected end of expression."⟩
      else
        .ok (.emote tok, rest)

private def parseSeqAux : Nat → List Char → Program → Except CompileError Program
  | 0, _, _ => .error ⟨"input_too_long", "Program exceeds parser token budget."⟩
  | fuel + 1, cs, revAcc =>
      let cs0 := skipSpaces cs
      match cs0 with
      | [] => .ok revAcc.reverse
      | _ => do
          let (expr, rest) ← parseTopExpr cs0
          match rest with
          | [] => .ok (expr :: revAcc).reverse
          | c :: _ =>
              if isSpaceChar c then
                parseSeqAux fuel rest (expr :: revAcc)
              else
                .error ⟨"syntax_error", "Separate adjacent expressions with whitespace."⟩

/-- Parse a complete BotgeLang program string into an AST [`Program`]. -/
def parseProgram (source : String) : Except CompileError Program :=
  let chars := source.toList
  let trimmed := skipSpaces chars
  if trimmed.isEmpty then
    .error ⟨"empty_program", "Provide at least one emote."⟩
  else
    parseSeqAux (trimmed.length + 1) trimmed []

theorem parseProgram_empty_err :
    parseProgram "" = .error ⟨"empty_program", "Provide at least one emote."⟩ := by
  rfl

end BotgeLangLean
