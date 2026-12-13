/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Temporal Transformation Monoid $\mathcal{T}$

Represents per-emote time transformations (`speed`, `reverse`, `freeze`, `loop`)
in canonical normal form with bounded rational denominators (`den ≤ 10000`)
so every emitted integer safely fits `u32` on the Rust consumer side.
-/

namespace BotgeLangLean

/-- Maximum allowed speed factor numerator (8x). -/
def MAX_SPEED_NUM : Nat := 8

/-- Maximum allowed speed factor denominator (1/4x). -/
def MAX_SPEED_DEN : Nat := 4

/-- Maximum allowed explicit loop count per emote. -/
def MAX_LOOPS : Nat := 8

/-- Maximum allowed rational denominator (`10000` => all numerators `≤ 80000 < u32::MAX`). -/
def MAX_RAT_DEN : Nat := 10000

/-- Canonical temporal transform on one emote. -/
inductive TemporalTransform where
  /-- Absorbing static frame sample at normalized position `num / den` in `[0, 1]`. -/
  | frozen (num den : Nat)
  /-- Bounded playback with rational speed `speedNum / speedDen`, reversal, and loops. -/
  | playing (speedNum speedDen : Nat) (reversed : Bool) (loops : Nat)
  deriving DecidableEq, Repr

instance : Inhabited TemporalTransform where
  default := .playing 1 1 false 1

namespace TemporalTransform

/-- Identity playback (`1x` forward, 1 loop). -/
def id : TemporalTransform := .playing 1 1 false 1

/-- Static validity predicate enforcing exact rational and denominator bounds. -/
def Valid : TemporalTransform → Prop
  | .frozen num den => 0 < den ∧ den ≤ MAX_RAT_DEN ∧ num ≤ den
  | .playing sn sd _ loops =>
      0 < sd ∧ sd ≤ MAX_RAT_DEN ∧
      sd ≤ MAX_SPEED_DEN * sn ∧ sn ≤ MAX_SPEED_NUM * sd ∧
      1 ≤ loops ∧ loops ≤ MAX_LOOPS

private def gcdNatAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdNatAux fuel b (a % b)

/-- Total Euclidean GCD for reducing rational speed and freeze ratios. -/
def gcdNat (a b : Nat) : Nat :=
  gcdNatAux (b + 1) a b

/-- Reduce a positive rational `(num, den)` to lowest terms. -/
def reduceRatio (num den : Nat) : Nat × Nat :=
  let g := gcdNat num den
  if g == 0 then (num, den) else (num / g, den / g)

/-- Apply rational speed factor `kn / kd` (`1/4 ≤ kn/kd ≤ 8`, `kd ≤ 10000`). -/
def applySpeed (kn kd : Nat) (t : TemporalTransform) : Option TemporalTransform :=
  if h : 0 < kd ∧ kd ≤ MAX_RAT_DEN ∧ kd ≤ MAX_SPEED_DEN * kn ∧ kn ≤ MAX_SPEED_NUM * kd then
    match t with
    | .frozen num den => some (.frozen num den)
    | .playing sn sd rev loops =>
        let (rn, rd) := reduceRatio (sn * kn) (sd * kd)
        if 0 < rd ∧ rd ≤ MAX_RAT_DEN ∧ rd ≤ MAX_SPEED_DEN * rn ∧ rn ≤ MAX_SPEED_NUM * rd then
          some (.playing rn rd rev loops)
        else
          none
  else
    let _ := h
    none

/-- Apply time reversal (`reverse`). Absorbed by `frozen`. -/
def applyReverse : TemporalTransform → TemporalTransform
  | .frozen num den => .frozen num den
  | .playing sn sd rev loops => .playing sn sd (!rev) loops

private def isReversed : TemporalTransform → Bool
  | .playing _ _ rev _ => rev
  | .frozen _ _ => false

/-- Apply frame freeze at `num / den` (`0 ≤ num / den ≤ 1`, `den ≤ 10000`).
    When the inner playback is reversed, samples at `(den - num) / den`. Absorbing. -/
def applyFreeze (num den : Nat) (t : TemporalTransform) : Option TemporalTransform :=
  if 0 < den ∧ den ≤ MAX_RAT_DEN ∧ num ≤ den then
    let effNum := if isReversed t then den - num else num
    let (rn, rd) := reduceRatio effNum den
    if 0 < rd ∧ rd ≤ MAX_RAT_DEN ∧ rn ≤ rd then
      some (.frozen rn rd)
    else
      some (.frozen effNum den)
  else
    none

/-- Apply explicit cycle repeat `n` (`1 ≤ n ≤ 8`). Absorbed by `frozen`. -/
def applyLoop (n : Nat) (t : TemporalTransform) : Option TemporalTransform :=
  if 1 ≤ n ∧ n ≤ MAX_LOOPS then
    match t with
    | .frozen num den => some (.frozen num den)
    | .playing sn sd rev loops =>
        let total := loops * n
        if total ≤ MAX_LOOPS then some (.playing sn sd rev total) else none
  else
    none

/-- Effective duration in milliseconds after applying `t` to raw duration `rawMs`. -/
def effectiveDurationMs (rawMs : Option Nat) (t : TemporalTransform) : Option Nat :=
  match rawMs, t with
  | none, _ => none
  | some _, .frozen _ _ => none
  | some ms, .playing sn sd _ loops =>
      if sn == 0 then none
      else
        let scaled := (ms * sd + sn - 1) / sn
        some (scaled * loops)

theorem id_valid : Valid id := by
  simp [id, Valid, MAX_RAT_DEN, MAX_SPEED_DEN, MAX_SPEED_NUM, MAX_LOOPS]

theorem applySpeed_valid {kn kd : Nat} {t next : TemporalTransform}
    (ht : Valid t) (hs : applySpeed kn kd t = some next) : Valid next := by
  unfold applySpeed at hs
  split at hs
  · cases t with
    | frozen num den =>
      simp at hs
      subst hs
      exact ht
    | playing sn sd rev loops =>
      dsimp only at hs
      split at hs
      · next hbound =>
        simp only [Option.some.injEq] at hs
        subst hs
        simp only [Valid] at ht ⊢
        exact ⟨hbound.1, hbound.2.1, hbound.2.2.1, hbound.2.2.2, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
      · simp at hs
  · simp at hs

theorem applyReverse_valid {t : TemporalTransform} (ht : Valid t) : Valid (applyReverse t) := by
  cases t with
  | frozen num den => exact ht
  | playing sn sd rev loops => exact ht

theorem applyFreeze_valid {num den : Nat} {t next : TemporalTransform}
    (hf : applyFreeze num den t = some next) : Valid next := by
  unfold applyFreeze at hf
  split at hf
  · next hraw =>
    dsimp only at hf
    let effNum := if isReversed t then den - num else num
    by_cases hred : 0 < (reduceRatio effNum den).2 ∧
        (reduceRatio effNum den).2 ≤ MAX_RAT_DEN ∧
        (reduceRatio effNum den).1 ≤ (reduceRatio effNum den).2
    · simp only [effNum] at hred
      simp only [hred, and_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact hred
    · simp only [effNum] at hred
      simp only [hred, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      refine ⟨hraw.1, hraw.2.1, ?_⟩
      split <;> omega
  · simp at hf

theorem applyFreeze_reversed_flips {num den sn sd loops : Nat}
    (hpos : 0 < den) (hden : den ≤ MAX_RAT_DEN) (hnum : num ≤ den) :
    let (rn, rd) := reduceRatio (den - num) den
    applyFreeze num den (.playing sn sd true loops) =
      some (if 0 < rd ∧ rd ≤ MAX_RAT_DEN ∧ rn ≤ rd then .frozen rn rd
            else .frozen (den - num) den) := by
  simp only [applyFreeze, isReversed, hpos, hden, hnum, and_true, ↓reduceIte]
  split <;> rfl

theorem applyLoop_valid {n : Nat} {t next : TemporalTransform}
    (ht : Valid t) (hl : applyLoop n t = some next) : Valid next := by
  unfold applyLoop at hl
  split at hl
  · next hn =>
    cases t with
    | frozen num den =>
      simp at hl
      subst hl
      exact ht
    | playing sn sd rev loops =>
      simp at hl
      obtain ⟨htot, hEq⟩ := hl
      cases hEq
      simp only [Valid] at ht ⊢
      have hpos : 1 ≤ loops * n := Nat.mul_pos ht.2.2.2.2.1 hn.1
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, hpos, htot⟩
  · simp at hl

theorem reverse_involutive (t : TemporalTransform) : applyReverse (applyReverse t) = t := by
  cases t with
  | frozen num den => rfl
  | playing sn sd rev loops => simp [applyReverse]

theorem freeze_duration_none (rawMs : Option Nat) (num den : Nat) :
    effectiveDurationMs rawMs (.frozen num den) = none := by
  cases rawMs <;> rfl

theorem freeze_absorbs_reverse (num den : Nat) :
    applyReverse (.frozen num den) = .frozen num den := by
  rfl

theorem freeze_absorbs_speed (kn kd num den : Nat) {next : TemporalTransform}
    (hs : applySpeed kn kd (.frozen num den) = some next) :
    next = .frozen num den := by
  unfold applySpeed at hs
  split at hs
  · simp at hs
    exact hs.symm
  · simp at hs

theorem freeze_absorbs_loop (n num den : Nat) {next : TemporalTransform}
    (hl : applyLoop n (.frozen num den) = some next) :
    next = .frozen num den := by
  unfold applyLoop at hl
  split at hl
  · simp at hl
    exact hl.symm
  · simp at hl

end TemporalTransform

end BotgeLangLean
