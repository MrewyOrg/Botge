/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Dihedral
import BotgeLangLean.Temporal
import BotgeLangLean.Syntax

/-!
# Normalization and Column Grouping

Fuses nested per-emote operators into canonical $D_4 \times \mathcal{T} \times \mathcal{C}$
transforms and partitions items into side-by-side columns using automatic overlay detection.
-/

namespace BotgeLangLean

/-- Maximum emote inputs allowed in one Botge composition (matches `botge-emotes`). -/
def MAX_INPUTS : Nat := 32

/-- Canonical fused transform for one emote input. -/
structure CanonicalTransform where
  /-- Fused dihedral spatial symmetry. -/
  dihedral : Dihedral
  /-- Fused temporal transform. -/
  temporal : TemporalTransform
  /-- Fused color/alpha transform. -/
  color : ColorTransform
  deriving DecidableEq, Repr, Inhabited

namespace CanonicalTransform

/-- Identity transform across all three orthogonal monoids. -/
def id : CanonicalTransform :=
  ⟨Dihedral.id, TemporalTransform.id, ColorTransform.id⟩

/-- Combined static validity invariant. -/
def Valid (t : CanonicalTransform) : Prop :=
  t.temporal.Valid ∧ t.color.Valid

theorem id_valid : Valid id :=
  ⟨TemporalTransform.id_valid, ColorTransform.id_valid⟩

end CanonicalTransform

/-- One resolved input with its catalog overlay flag and canonical transform. -/
structure CompiledItem where
  /-- Emote token as written by the caller. -/
  token : String
  /-- Whether catalog auto-detection marks this item as an overlay. -/
  overlay : Bool
  /-- Fused canonical transform. -/
  transform : CanonicalTransform
  deriving DecidableEq, Repr, Inhabited

/-- A horizontal column of stacked layers (one base plus subsequent overlays). -/
abbrev Column := List CompiledItem

/-- Verified flat render plan emitted by the BotgeLang compiler. -/
structure RenderPlan where
  /-- Ordered input items (`1 ≤ length ≤ 32`). -/
  items : List CompiledItem
  /-- Automatic column partition matching `botge-emotes::layout`. -/
  columns : List Column
  deriving DecidableEq, Repr, Inhabited

/-- Map a [`RotateAngle`] to its [`Dihedral`] group element. -/
def angleToDihedral : RotateAngle → Dihedral
  | .deg90 => Dihedral.rot90
  | .deg180 => Dihedral.rot180
  | .deg270 => Dihedral.rot270

/-- Compile one emote expression into its leaf token and canonical transform. -/
def compileExpr : EmoteExpr → Except CompileError (String × CanonicalTransform)
  | .emote tok =>
      if tok.isEmpty then
        .error ⟨"empty_token", "Emote token cannot be empty."⟩
      else
        .ok (tok, CanonicalTransform.id)
  | .rotate inner angle => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with dihedral := Dihedral.mul (angleToDihedral angle) t.dihedral })
  | .flipH inner => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with dihedral := Dihedral.mul Dihedral.flipH t.dihedral })
  | .flipV inner => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with dihedral := Dihedral.mul Dihedral.flipV t.dihedral })
  | .speed inner num den => do
      let (tok, t) ← compileExpr inner
      match TemporalTransform.applySpeed num den t.temporal with
      | some next => .ok (tok, { t with temporal := next })
      | none =>
          .error ⟨"invalid_speed", "Speed factor must stay between 0.25x and 8x."⟩
  | .reverse inner => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with temporal := TemporalTransform.applyReverse t.temporal })
  | .freeze inner num den => do
      let (tok, t) ← compileExpr inner
      match TemporalTransform.applyFreeze num den t.temporal with
      | some next => .ok (tok, { t with temporal := next })
      | none =>
          .error ⟨"invalid_freeze", "Freeze position must stay between 0 and 1."⟩
  | .loop inner count => do
      let (tok, t) ← compileExpr inner
      match TemporalTransform.applyLoop count t.temporal with
      | some next => .ok (tok, { t with temporal := next })
      | none =>
          .error ⟨"invalid_loop", "Loop count must stay between 1 and 8."⟩
  | .invert inner => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with color := ColorTransform.applyInvert t.color })
  | .grayscale inner => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with color := ColorTransform.applyGrayscale t.color })
  | .hue inner deg => do
      let (tok, t) ← compileExpr inner
      .ok (tok, { t with color := ColorTransform.applyHue deg t.color })
  | .tint inner rgb => do
      let (tok, t) ← compileExpr inner
      match ColorTransform.applyTint rgb t.color with
      | some next => .ok (tok, { t with color := next })
      | none =>
          .error ⟨"invalid_tint", "Tint RGB channels must be between 0 and 255."⟩
  | .opacity inner bps => do
      let (tok, t) ← compileExpr inner
      match ColorTransform.applyOpacity bps t.color with
      | some next => .ok (tok, { t with color := next })
      | none =>
          .error ⟨"invalid_opacity", "Opacity must stay between 0 and 1."⟩

/-- Tail-recursive column accumulator grouping leading/following overlays into columns. -/
def groupColumnsAux (revCols : List Column) (cur : Column) :
    List CompiledItem → List Column
  | [] =>
      let cols := if cur.isEmpty then revCols else cur.reverse :: revCols
      cols.reverse
  | item :: rest =>
      if item.overlay then
        groupColumnsAux revCols (item :: cur) rest
      else
        let nextRev := if cur.isEmpty then revCols else cur.reverse :: revCols
        groupColumnsAux nextRev [item] rest

/-- Partition items into columns: each non-overlay starts a column, matching `layout.rs`. -/
def groupColumns : List CompiledItem → List Column
  | [] => []
  | first :: rest => groupColumnsAux [] [first] rest

/-- Compile each expression in a program into an item with its catalog overlay flag. -/
def compileList (isOverlay : String → Bool) :
    Program → Except CompileError (List CompiledItem)
  | [] => .ok []
  | e :: rest => do
      let (tok, tf) ← compileExpr e
      let tail ← compileList isOverlay rest
      .ok (⟨tok, isOverlay tok, tf⟩ :: tail)

/-- Compile a non-empty bounded program with automatic overlay detection into a [`RenderPlan`]. -/
def compileProgram (prog : Program) (isOverlay : String → Bool) :
    Except CompileError RenderPlan := do
  if prog.isEmpty then
    .error ⟨"empty_program", "Provide at least one emote."⟩
  else if prog.length > MAX_INPUTS then
    .error ⟨"too_many_inputs", "Use at most 32 emotes in one composition."⟩
  else
    let items ← compileList isOverlay prog
    .ok ⟨items, groupColumns items⟩

end BotgeLangLean
