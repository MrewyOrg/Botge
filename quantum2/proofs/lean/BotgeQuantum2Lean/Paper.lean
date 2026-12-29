/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.CayleyResolvent
public import BotgeQuantum2Lean.Core.StoneTheorem
public import BotgeQuantum2Lean.Core.StoneFormula
public import BotgeQuantum2Lean.Core.RAGE

/-!
# Theorem-to-LaTeX Label Registry (`botge-quantum2.tex`)

Thin theorem aliases mapping each audited theorem in `BotgeQuantum2Lean` to its canonical
`\label{...}` in `quantum2/docs/botge-quantum2.tex` (matching
`BotgeQuantum2Lean.AuditAxioms.texLabels`).
-/

namespace BotgeQuantum2Lean.Paper

@[expose] public section

/-- Label `thm:q2-selfadjoint-resolvent` (Part 0, Theorem 0.1). -/
alias thm_selfadjoint_resolvent :=
  BotgeQuantum2Lean.Core.thm_selfadjoint_resolvent

/-- Label `thm:q2-stone-unitary-group` (Part 0, Theorem 0.2). -/
alias thm_stone_unitary_group :=
  BotgeQuantum2Lean.Core.thm_stone_unitary_group

/-- Label `thm:q2-spectral-stone-formula` (Part 0, Theorem 0.3). -/
alias thm_spectral_stone_formula :=
  BotgeQuantum2Lean.Core.thm_spectral_stone_formula

/-- Label `thm:q2-rage-theorem` (Part 0, Theorem 0.4). -/
alias thm_rage_theorem :=
  BotgeQuantum2Lean.Core.thm_rage_theorem

end

end BotgeQuantum2Lean.Paper
