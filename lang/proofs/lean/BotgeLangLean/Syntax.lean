/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Color

/-!
# Abstract Syntax of BotgeLang

Defines the surface AST [`EmoteExpr`], programs (ordered lists of expressions),
and structured compilation diagnostics [`CompileError`]. No `let` or `fn`
constructs exist: every operator targets a single emote expression.
-/

namespace BotgeLangLean

/-- Supported $D_4$ quarter-turn rotation angles. -/
inductive RotateAngle where
  | deg90
  | deg180
  | deg270
  deriving DecidableEq, Repr, Inhabited

/-- Structured compiler error with stable machine code and safe Discord message. -/
structure CompileError where
  /-- Machine-readable error code. -/
  code : String
  /-- User-facing explanation without internal details. -/
  message : String
  deriving DecidableEq, Repr, Inhabited

/-- Single-emote AST expression with nested modifiers. -/
inductive EmoteExpr where
  /-- Leaf emote token (name, `7tv:<id>`, or Discord `<:name:id>`). -/
  | emote (token : String)
  /-- Counter-clockwise rotation by 90, 180, or 270 degrees. -/
  | rotate (expr : EmoteExpr) (angle : RotateAngle)
  /-- Horizontal flip ($x \mapsto -x$). -/
  | flipH (expr : EmoteExpr)
  /-- Vertical flip ($y \mapsto -y$). -/
  | flipV (expr : EmoteExpr)
  /-- Rational playback speed multiplier `num / den` (`1/4 ≤ k ≤ 8`). -/
  | speed (expr : EmoteExpr) (num den : Nat)
  /-- Time reversal. -/
  | reverse (expr : EmoteExpr)
  /-- Freeze playback at normalized position `num / den` (`0 ≤ t ≤ 1`). -/
  | freeze (expr : EmoteExpr) (num den : Nat)
  /-- Repeat playback cycle `count` times (`1 ≤ count ≤ 8`). -/
  | loop (expr : EmoteExpr) (count : Nat)
  /-- Invert RGB channels. -/
  | invert (expr : EmoteExpr)
  /-- Convert to grayscale. -/
  | grayscale (expr : EmoteExpr)
  /-- Shift hue by signed integer degrees. -/
  | hue (expr : EmoteExpr) (degrees : Int)
  /-- Tint using an sRGB color. -/
  | tint (expr : EmoteExpr) (color : Rgb)
  /-- Scale alpha opacity in basis points (`0..=10000`). -/
  | opacity (expr : EmoteExpr) (bps : Nat)
  deriving DecidableEq, Repr

/-- A BotgeLang program is an ordered sequence of single-emote expressions. -/
abbrev Program := List EmoteExpr

end BotgeLangLean
