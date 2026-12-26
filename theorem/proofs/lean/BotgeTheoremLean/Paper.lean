/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeTheoremLean.BotgeTheorem
public import BotgeTheoremLean.Normalization

/-!
# Theorem-to-LaTeX Label Registry (`botge-theorem.tex`)

Thin theorem aliases mapping the theorems in `BotgeTheoremLean` to their `\label{...}` entries
in `theorem/docs/botge-theorem.tex` (matching `BotgeTheoremLean.AuditAxioms.texLabels`).
-/

@[expose] public section

namespace BotgeTheoremLean.Paper

/-- Label `thm:botge-theorem`. -/
alias thm_botge_theorem := BotgeTheoremLean.thm_botge_theorem

/-- Label `thm:botge-wavelet-boost`. -/
alias thm_botge_wavelet_boost := BotgeTheoremLean.thm_botge_wavelet_boost

/-- Label `thm:botge-contrast-norm`. -/
alias thm_botge_contrast_norm := BotgeTheoremLean.thm_botge_contrast_norm

end BotgeTheoremLean.Paper
