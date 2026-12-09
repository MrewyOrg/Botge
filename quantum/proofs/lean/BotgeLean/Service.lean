/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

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
