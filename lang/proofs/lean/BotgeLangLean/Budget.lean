/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeLangLean.Normalize

/-!
# Resource Budget Soundness

Proves that every compiled [`RenderPlan`] preserves input order across columns
and satisfies Botge's input count (`1..=32`) and per-operator bounds.
-/

namespace BotgeLangLean

/-- Validity predicate for a compiled item. -/
def CompiledItem.Valid (item : CompiledItem) : Prop :=
  !item.token.isEmpty ∧ item.transform.Valid

/-- Global budget and partition invariant on a compiled [`RenderPlan`]. -/
def RenderPlan.BudgetSound (plan : RenderPlan) : Prop :=
  1 ≤ plan.items.length ∧
  plan.items.length ≤ MAX_INPUTS ∧
  plan.columns.flatten = plan.items ∧
  (∀ item, item ∈ plan.items → item.Valid)

private theorem groupColumnsAux_flatten (revCols : List Column) (cur : Column)
    (rest : List CompiledItem) :
    (groupColumnsAux revCols cur rest).flatten =
      revCols.reverse.flatten ++ cur.reverse ++ rest := by
  induction rest generalizing revCols cur with
  | nil =>
    unfold groupColumnsAux
    by_cases h : cur.isEmpty
    · have hnil : cur = [] := List.isEmpty_iff.mp h
      subst hnil
      simp [List.reverse_nil]
    · simp [h]
  | cons item rest ih =>
    unfold groupColumnsAux
    by_cases hov : item.overlay
    · simp only [hov, ↓reduceIte]
      rw [ih revCols (item :: cur)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [hov, Bool.false_eq_true, ↓reduceIte]
      by_cases hcur : cur.isEmpty
      · have hnil : cur = [] := List.isEmpty_iff.mp hcur
        subst hnil
        simp only [List.isEmpty_nil, ↓reduceIte]
        rw [ih revCols [item]]
        simp
      · have hfalse : cur.isEmpty = false := Bool.eq_false_iff.mpr hcur
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [ih (cur.reverse :: revCols) [item]]
        simp [List.reverse_cons, List.append_assoc]

theorem groupColumns_flatten (items : List CompiledItem) :
    (groupColumns items).flatten = items := by
  cases items with
  | nil => rfl
  | cons first rest =>
    unfold groupColumns
    rw [groupColumnsAux_flatten [] [first] rest]
    simp

theorem compileExpr_valid {e : EmoteExpr} {tok : String} {tf : CanonicalTransform}
    (h : compileExpr e = .ok (tok, tf)) : !tok.isEmpty ∧ tf.Valid := by
  induction e generalizing tok tf with
  | emote s =>
    unfold compileExpr at h
    split at h
    · simp at h
    · next hne =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Bool.eq_false_iff.mpr hne ▸ rfl, CanonicalTransform.id_valid⟩
  | rotate inner angle ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      have hv := ih hc
      obtain ⟨rfl, rfl⟩ := h
      exact hv
  | flipH inner ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      have hv := ih hc
      obtain ⟨rfl, rfl⟩ := h
      exact hv
  | flipV inner ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      have hv := ih hc
      obtain ⟨rfl, rfl⟩ := h
      exact hv
  | speed inner num den ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases hs : TemporalTransform.applySpeed num den tf0.temporal with
      | none => simp [hs] at h
      | some next =>
        simp [hs] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := ih hc
        exact ⟨hv.1, TemporalTransform.applySpeed_valid hv.2.1 hs, hv.2.2⟩
  | reverse inner ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv := ih hc
      exact ⟨hv.1, TemporalTransform.applyReverse_valid hv.2.1, hv.2.2⟩
  | freeze inner num den ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases hf : TemporalTransform.applyFreeze num den tf0.temporal with
      | none => simp [hf] at h
      | some next =>
        simp [hf] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := ih hc
        exact ⟨hv.1, TemporalTransform.applyFreeze_valid hf, hv.2.2⟩
  | loop inner count ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases hl : TemporalTransform.applyLoop count tf0.temporal with
      | none => simp [hl] at h
      | some next =>
        simp [hl] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := ih hc
        exact ⟨hv.1, TemporalTransform.applyLoop_valid hv.2.1 hl, hv.2.2⟩
  | invert inner ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv := ih hc
      exact ⟨hv.1, hv.2.1, ColorTransform.applyInvert_valid hv.2.2⟩
  | grayscale inner ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv := ih hc
      exact ⟨hv.1, hv.2.1, ColorTransform.applyGrayscale_valid hv.2.2⟩
  | hue inner deg ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv := ih hc
      exact ⟨hv.1, hv.2.1, ColorTransform.applyHue_valid deg hv.2.2⟩
  | tint inner rgb ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases ht : ColorTransform.applyTint rgb tf0.color with
      | none => simp [ht] at h
      | some next =>
        simp [ht] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := ih hc
        exact ⟨hv.1, hv.2.1, ColorTransform.applyTint_valid hv.2.2 ht⟩
  | opacity inner bps ih =>
    unfold compileExpr at h
    cases hc : compileExpr inner with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨t0, tf0⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases ho : ColorTransform.applyOpacity bps tf0.color with
      | none => simp [ho] at h
      | some next =>
        simp [ho] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := ih hc
        exact ⟨hv.1, hv.2.1, ColorTransform.applyOpacity_valid hv.2.2 ho⟩

private theorem compileList_props {isOverlay : String → Bool} {prog : Program}
    {items : List CompiledItem} (h : compileList isOverlay prog = .ok items) :
    items.length = prog.length ∧ (∀ item, item ∈ items → item.Valid) := by
  induction prog generalizing items with
  | nil =>
    simp [compileList] at h
    subst h
    exact ⟨rfl, fun _ hmem => by cases hmem⟩
  | cons e rest ih =>
    unfold compileList at h
    cases hc : compileExpr e with
    | error err => simp [hc, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨tok, tf⟩ := pair
      simp [hc, bind, Except.bind] at h
      cases hl : compileList isOverlay rest with
      | error err => simp [hl] at h
      | ok tail =>
        simp [hl] at h
        subst h
        obtain ⟨hlen, hvalid⟩ := ih hl
        refine ⟨by simp [hlen], ?_⟩
        intro item hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact compileExpr_valid hc
        · exact hvalid item htail

theorem compileProgram_budget_sound {prog : Program} {isOverlay : String → Bool}
    {plan : RenderPlan} (h : compileProgram prog isOverlay = .ok plan) :
    plan.BudgetSound := by
  unfold compileProgram at h
  split at h
  · simp at h
  · next hne =>
    split at h
    · simp at h
    · next hmax =>
      simp [bind, Except.bind] at h
      cases hl : compileList isOverlay prog with
      | error err => simp [hl] at h
      | ok items =>
        simp [hl] at h
        subst h
        obtain ⟨hlen, hvalid⟩ := compileList_props hl
        have hpos : 1 ≤ items.length := by
          rw [hlen]
          exact Nat.pos_of_ne_zero fun hz =>
            hne (List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero hz))
        have hle : items.length ≤ MAX_INPUTS := by
          rw [hlen]
          omega
        exact ⟨hpos, hle, groupColumns_flatten items, hvalid⟩

end BotgeLangLean
