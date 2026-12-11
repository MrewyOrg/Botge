/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Order.Defs.LinearOrder

/-!
# Service conventions (Appendix A)
-/

namespace BotgeLean

@[expose] public section

/-- Identifier order (`def:order`): a fixed hash, then the identifier. Names are not in the key. -/
def orderKey {α : Type} (hash : α → UInt64) (id : α) : UInt64 × α := (hash id, id)

theorem def_order {α : Type} (hash : α → UInt64) (id₁ id₂ : α) :
    orderKey hash id₁ = orderKey hash id₂ ↔ hash id₁ = hash id₂ ∧ id₁ = id₂ := by
  simp [orderKey]

/-- `orderKey` is injective regardless of hash collisions, because the identifier breaks ties. -/
theorem orderKey_injective {α : Type} (hash : α → UInt64) :
    Function.Injective (orderKey hash) := by
  intro id₁ id₂ h
  exact ((def_order hash id₁ id₂).mp h).2

/-- Strict lexicographic comparison on `(hash id, id)`. -/
def orderLt {α : Type} [LT α] (hash : α → UInt64) (id₁ id₂ : α) : Prop :=
  Prod.Lex (· < ·) (· < ·) (orderKey hash id₁) (orderKey hash id₂)

private theorem prod_lex_iff {γ α : Type} (r : γ → γ → Prop) (s : α → α → Prop) (x y : γ × α) :
    Prod.Lex r s x y ↔ r x.1 y.1 ∨ (x.1 = y.1 ∧ s x.2 y.2) := by
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Prod.Lex.left _ _ hlt
    · rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      dsimp only at heq hlt
      subst heq
      exact Prod.Lex.right _ hlt

private theorem uint64_lt_iff (u v : UInt64) : u < v ↔ u.toNat < v.toNat := Iff.rfl

/-- `orderLt` is irreflexive on any preorder. -/
theorem orderLt_irrefl {α : Type} [Preorder α] (hash : α → UInt64) (a : α) :
    ¬ orderLt hash a a := by
  rw [orderLt, prod_lex_iff, uint64_lt_iff]
  rintro (hlt | ⟨_, hlt⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

/-- `orderLt` is transitive on any partial order. -/
theorem orderLt_trans {α : Type} [PartialOrder α] (hash : α → UInt64) {a b c : α}
    (hab : orderLt hash a b) (hbc : orderLt hash b c) : orderLt hash a c := by
  rw [orderLt, prod_lex_iff] at hab hbc ⊢
  simp only [orderKey, uint64_lt_iff] at hab hbc ⊢
  rcases hab with h₁ | ⟨heq₁, hlt₁⟩ <;> rcases hbc with h₂ | ⟨heq₂, hlt₂⟩
  · exact Or.inl (Nat.lt_trans h₁ h₂)
  · rw [← heq₂]
    exact Or.inl h₁
  · rw [heq₁]
    exact Or.inl h₂
  · refine Or.inr ⟨heq₁.trans heq₂, lt_trans hlt₁ hlt₂⟩

/-- `orderLt` is trichotomous on any linear order, making it a strict total order. -/
theorem orderLt_trichotomous {α : Type} [LinearOrder α] (hash : α → UInt64) (a b : α) :
    orderLt hash a b ∨ a = b ∨ orderLt hash b a := by
  rw [orderLt, orderLt, prod_lex_iff, prod_lex_iff]
  simp only [orderKey, uint64_lt_iff]
  rcases Nat.lt_trichotomy (hash a).toNat (hash b).toNat with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have heqU : hash a = hash b := UInt64.toNat_inj.mp heq
    rcases lt_trichotomy a b with ha | rfl | hb
    · exact Or.inl (Or.inr ⟨heqU, ha⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heqU.symm, hb⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- An identifier paired with a mutable display label. -/
structure LabeledId (α β : Type) where
  /-- Canonical identifier used in `orderKey`. -/
  id : α
  /-- Mutable display label excluded from `orderKey`. -/
  label : β

/-- Relabeling leaves `orderKey` and `orderLt` completely invariant. -/
theorem orderKey_label_independent {α β : Type} [LT α] (hash : α → UInt64)
    (id : α) (label₁ label₂ : β) :
    let x₁ : LabeledId α β := ⟨id, label₁⟩
    let x₂ : LabeledId α β := ⟨id, label₂⟩
    orderKey hash x₁.id = orderKey hash x₂.id ∧
      (∀ z : α, (orderLt hash x₁.id z ↔ orderLt hash x₂.id z) ∧
        (orderLt hash z x₁.id ↔ orderLt hash z x₂.id)) :=
  ⟨rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- A byte is ASCII when its value is below 128. -/
def asciiByte (byte : Fin 256) : Prop := byte.val < 128

/-- `rem:operations`: a non-ASCII authorization cannot match an ASCII bearer secret. -/
theorem rem_operations {expected supplied : List (Fin 256)}
    (hsecret : ∀ byte ∈ expected, asciiByte byte)
    (hauth : ∃ byte ∈ supplied, ¬ asciiByte byte) : supplied ≠ expected := by
  intro same
  subst same
  obtain ⟨byte, member, nonAscii⟩ := hauth
  exact nonAscii (hsecret byte member)

end

end BotgeLean
