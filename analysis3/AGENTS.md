# Analysis Book Three proof guidance

These rules add to the [root guidance](../AGENTS.md) and mirror
[Analysis Book Two](../analysis2/AGENTS.md). There is **no Python sidecar, no Rust crate, no Discord
command, and no numerical certificate pipeline** here: `analysis3/` is a standalone,
pure-abstraction Lean 4 and Mathlib formalization of modern harmonic analysis, Littlewood–Paley
theory, Besov and Triebel–Lizorkin spaces, and Bony's paradifferential calculus on `𝕋ⁿ`.

- `analysis3/docs/botge-analysis3.tex` is the formal specification synced 1-to-1 with
  `AuditAxioms.lean` and `spec.json` (checked by `scripts/botge_dev/proofs/analysis3_tex.py`), and
  `analysis3/docs/botge-analysis3-book.tex` is the companion explanatory monograph; keep both synced
  with `BotgeAnalysis3Lean.Paper` and run `.venv/bin/botge-dev proofs analysis3` after changes.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` audits every declaration (including
  `private` definitions and theorems) with `trustLevel := 0` and `OLeanLevel.private` and allows
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Lean: exact 5-line MIT license header, `module` + `public import` + `@[expose] public section` on
  every library module, `defaultTargets` library-only (`['BotgeAnalysis3Lean']`), docstrings on all
  public `def`/`abbrev`/`structure` declarations (`docBlame`), `warningAsError = true`, line length
  ≤ 100 columns, and file length ≤ 1,500 lines.
- Always `cd analysis3/proofs/lean` before invoking `lake` or `lean` so `elan` selects the pinned
  `lean-toolchain`. Run `lake env leanchecker` sequentially per submodule (skip the empty root
  module `BotgeAnalysis3Lean`).
- LaTeX: follow `docs/latex/botge-spec.sty` and the exact 9-line deterministic preamble required by
  `scripts/botge_dev/quality/latex.py`. Compile with `TEXINPUTS=docs/latex:` and verify both dark
  (`\BotgeDarkMode=1`, checked-in PDF) and light (`\BotgeDarkMode=0`) modes with zero warnings,
  overfull/underfull boxes, unused labels, or unused citations.
