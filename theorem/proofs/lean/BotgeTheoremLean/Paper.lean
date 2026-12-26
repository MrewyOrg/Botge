/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeTheoremLean.BotgeTheorem

/-!
# Theorem-to-LaTeX Label Registry (`botge-theorem.tex`)

Thin theorem alias mapping the Botge Theorem in `BotgeTheoremLean` to `\label{thm:botge-theorem}`
in `theorem/docs/botge-theorem.tex` (matching `BotgeTheoremLean.AuditAxioms.texLabels`).
-/

@[expose] public section

namespace BotgeTheoremLean.Paper

/-- Label `thm:botge-theorem`. -/
alias thm_botge_theorem := BotgeTheoremLean.thm_botge_theorem

end BotgeTheoremLean.Paper
