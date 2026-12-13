/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Color Transformation Monoid $\mathcal{C}$

Canonical color and alpha adjustments per emote in fixed pipeline stage order:
`hue → grayscale → tint → invert → opacity`, with `hue` in `[0, 359]` degrees,
byte RGB `tint`, and `opacity` in basis points (`0..=10000`).
-/

namespace BotgeLangLean

/-- Maximum opacity in basis points ($10000 = 1.0000$). -/
def MAX_OPACITY_BPS : Nat := 10000

/-- 24-bit sRGB color value for `tint`. -/
structure Rgb where
  /-- Red channel `0..255`. -/
  r : Nat
  /-- Green channel `0..255`. -/
  g : Nat
  /-- Blue channel `0..255`. -/
  b : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Byte-range validity for [`Rgb`]. -/
def Rgb.Valid (c : Rgb) : Prop :=
  c.r < 256 ∧ c.g < 256 ∧ c.b < 256

/-- Canonical color transform state for one emote. -/
structure ColorTransform where
  /-- Whether RGB channels are inverted (`negate`). -/
  invert : Bool
  /-- Whether saturation is collapsed (`grayscale`). -/
  grayscale : Bool
  /-- Hue rotation in degrees, normalized to `0..359`. -/
  hueDeg : Nat
  /-- Optional last applied RGB tint color. -/
  tint : Option Rgb
  /-- Opacity multiplier in basis points (`0..=10000`). -/
  opacityBps : Nat
  deriving DecidableEq, Repr

instance : Inhabited ColorTransform where
  default := ⟨false, false, 0, none, MAX_OPACITY_BPS⟩

namespace ColorTransform

/-- Identity color transform. -/
def id : ColorTransform := ⟨false, false, 0, none, MAX_OPACITY_BPS⟩

/-- Static invariant for [`ColorTransform`]. -/
def Valid (c : ColorTransform) : Prop :=
  c.hueDeg < 360 ∧ c.opacityBps ≤ MAX_OPACITY_BPS ∧ (∀ rgb, c.tint = some rgb → rgb.Valid)

/-- Toggle RGB channel inversion (`invert² = id`). -/
def applyInvert (c : ColorTransform) : ColorTransform :=
  { c with invert := !c.invert }

/-- Collapse to grayscale (`grayscale² = grayscale`). -/
def applyGrayscale (c : ColorTransform) : ColorTransform :=
  { c with grayscale := true }

/-- Normalize signed integer degrees into `0..359`. -/
def normHue (deg : Int) : Nat :=
  (deg % 360).toNat

/-- Compose hue shift modulo 360 degrees. -/
def applyHue (deg : Int) (c : ColorTransform) : ColorTransform :=
  { c with hueDeg := (c.hueDeg + normHue deg) % 360 }

/-- Apply RGB tint when channels are valid bytes. -/
def applyTint (rgb : Rgb) (c : ColorTransform) : Option ColorTransform :=
  if rgb.r < 256 ∧ rgb.g < 256 ∧ rgb.b < 256 then
    some { c with tint := some rgb }
  else
    none

/-- Multiply opacity by `bps / 10000` (`0 ≤ bps ≤ 10000`), rounding down. -/
def applyOpacity (bps : Nat) (c : ColorTransform) : Option ColorTransform :=
  if bps ≤ MAX_OPACITY_BPS then
    some { c with opacityBps := (c.opacityBps * bps) / MAX_OPACITY_BPS }
  else
    none

theorem id_valid : Valid id := by
  simp [id, Valid, MAX_OPACITY_BPS]

theorem applyInvert_valid {c : ColorTransform} (hc : Valid c) : Valid (applyInvert c) := by
  simpa [applyInvert, Valid] using hc

theorem applyGrayscale_valid {c : ColorTransform} (hc : Valid c) : Valid (applyGrayscale c) := by
  simpa [applyGrayscale, Valid] using hc

theorem applyHue_valid (deg : Int) {c : ColorTransform} (hc : Valid c) :
    Valid (applyHue deg c) := by
  refine ⟨Nat.mod_lt _ (by decide), ?_, ?_⟩
  · exact hc.2.1
  · exact hc.2.2

theorem applyTint_valid {rgb : Rgb} {c next : ColorTransform}
    (hc : Valid c) (ht : applyTint rgb c = some next) : Valid next := by
  unfold applyTint at ht
  split at ht
  · next hrgb =>
    simp at ht
    subst ht
    refine ⟨hc.1, hc.2.1, ?_⟩
    intro x hx
    simp at hx
    subst hx
    exact hrgb
  · simp at ht

private theorem mul_div_le_cap {a b cap : Nat} (hcap : cap > 0) (ha : a ≤ cap) (hb : b ≤ cap) :
    (a * b) / cap ≤ cap := by
  have hmul : a * b ≤ cap * cap := Nat.mul_le_mul ha hb
  have hdiv : (a * b) / cap ≤ (cap * cap) / cap := Nat.div_le_div_right hmul
  simpa [Nat.mul_div_cancel _ hcap] using hdiv

theorem applyOpacity_valid {bps : Nat} {c next : ColorTransform}
    (hc : Valid c) (ho : applyOpacity bps c = some next) : Valid next := by
  unfold applyOpacity at ho
  split at ho
  · next hbps =>
    simp at ho
    subst ho
    refine ⟨hc.1, ?_, hc.2.2⟩
    exact mul_div_le_cap (by decide : MAX_OPACITY_BPS > 0) hc.2.1 hbps
  · simp at ho

theorem invert_involutive (c : ColorTransform) : applyInvert (applyInvert c) = c := by
  cases c with | mk inv gray hue tint op =>
  simp [applyInvert]

theorem grayscale_idempotent (c : ColorTransform) :
    applyGrayscale (applyGrayscale c) = applyGrayscale c := by
  cases c with | mk inv gray hue tint op =>
  simp [applyGrayscale]

theorem hue_mod_add (a b : Int) (c : ColorTransform) :
    (applyHue b (applyHue a c)).hueDeg = (c.hueDeg + normHue a + normHue b) % 360 := by
  simp only [applyHue]
  rw [Nat.mod_add_mod]

end ColorTransform

end BotgeLangLean
