/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Budget

/-!
# Rewrite Soundness and Determinism

Proves algebraic fusion/cancellation theorems on [`compileExpr`] and
determinism/order preservation on [`compileProgram`].
-/

namespace BotgeLangLean

theorem compileExpr_rotate_fusion (e : EmoteExpr) :
    compileExpr (.rotate (.rotate e .deg90) .deg270) = compileExpr e := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind, angleToDihedral]
    have hrot : Dihedral.mul Dihedral.rot270 (Dihedral.mul Dihedral.rot90 tf.dihedral) =
        tf.dihedral := by
      rw [← Dihedral.mul_assoc]
      change Dihedral.mul Dihedral.id tf.dihedral = tf.dihedral
      exact Dihedral.id_mul tf.dihedral
    simp [hrot]

theorem compileExpr_flipH_cancel (e : EmoteExpr) :
    compileExpr (.flipH (.flipH e)) = compileExpr e := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind]
    simp [Dihedral.flipH_involutive]

theorem compileExpr_flipV_cancel (e : EmoteExpr) :
    compileExpr (.flipV (.flipV e)) = compileExpr e := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind]
    simp [Dihedral.flipV_involutive]

theorem compileExpr_invert_cancel (e : EmoteExpr) :
    compileExpr (.invert (.invert e)) = compileExpr e := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind]
    simp [ColorTransform.invert_involutive]

theorem compileExpr_grayscale_idem (e : EmoteExpr) :
    compileExpr (.grayscale (.grayscale e)) = compileExpr (.grayscale e) := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind]
    simp [ColorTransform.grayscale_idempotent]

theorem compileExpr_reverse_cancel (e : EmoteExpr) :
    compileExpr (.reverse (.reverse e)) = compileExpr e := by
  cases hc : compileExpr e with
  | error err => simp [compileExpr, hc, bind, Except.bind]
  | ok pair =>
    obtain ⟨tok, tf⟩ := pair
    simp only [compileExpr, hc, bind, Except.bind]
    simp [TemporalTransform.reverse_involutive]

theorem compile_plain_stack_tokens (tokens : List String) (isOverlay : String → Bool)
    (hne : ¬tokens.isEmpty) (hle : tokens.length ≤ MAX_INPUTS)
    (htok : ∀ t, t ∈ tokens → !t.isEmpty) {plan : RenderPlan}
    (h : compileProgram (tokens.map .emote) isOverlay = .ok plan) :
    plan.items.map (·.token) = tokens := by
  have h1 : ∀ ts : List String, (∀ t, t ∈ ts → !t.isEmpty) →
      ∃ items, compileList isOverlay (ts.map .emote) = .ok items ∧
        items.map (·.token) = ts := by
    intro ts hts
    induction ts with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
      have hx : !x.isEmpty := hts x (by simp)
      have hx' : x.isEmpty = false := by simpa using hx
      have hxs : ∀ t, t ∈ xs → !t.isEmpty := fun t ht => hts t (by simp [ht])
      obtain ⟨tail, htail, hmap⟩ := ih hxs
      refine ⟨⟨x, isOverlay x, CanonicalTransform.id⟩ :: tail, ?_, by simp [hmap]⟩
      simp [compileList, compileExpr, hx', htail, bind, Except.bind]
  obtain ⟨items, hlist, hmap⟩ := h1 tokens htok
  unfold compileProgram at h
  have hneMap : (tokens.map EmoteExpr.emote).isEmpty = false := by
    cases tokens with
    | nil => contradiction
    | cons _ _ => rfl
  have hnotlt : ¬MAX_INPUTS < tokens.length := Nat.not_lt_of_ge hle
  simp [hneMap, hnotlt, hlist, bind, Except.bind] at h
  subst h
  exact hmap

end BotgeLangLean
