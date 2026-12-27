# Botge Theorem proof guidance

These rules add to the [root guidance](../AGENTS.md) and mirror
[Analysis Book Three](../analysis3/AGENTS.md). There is **no Python sidecar, no Rust crate, no
Discord command, and no numerical certificate pipeline** here: `theorem/` is a standalone,
pure-abstraction Lean 4 formalization of the Botge Theorem importing
`BotgeAnalysis3Lean.Core.CalderonMellin` and `BotgeAnalysis3Lean.Paradifferential` via Lake local
path dependency.

- `theorem/docs/botge-theorem.tex` is the formal specification synced 1-to-1 with `AuditAxioms.lean`
  and `spec.json` (checked by `scripts/botge_dev/proofs/theorem_tex.py`). Keep software-layer tokens
  (`emote`, `7TV`, `Discord`, `Rust`, `Python`, `sidecar`, etc.) out of `botge-theorem.tex`; explain
  the `(base, overlay)` emote interpretation in `docs/src/content/docs/science/theorem.md`.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` audits every declaration (including
  `private` declarations) with `trustLevel := 0` and `OLeanLevel.private` and allows only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Lean: exact 5-line MIT license header, `module` + `public import` + `@[expose] public section` on
  every library module, `defaultTargets = ['BotgeTheoremLean']`, docstrings on all public
  `def`/`abbrev`/`structure` declarations, `warningAsError = true`, line length ≤ 100 columns, and
  file length ≤ 1,500 lines.
- Always `cd theorem/proofs/lean` before invoking `lake` or `lean` so `elan` selects the pinned
  `lean-toolchain`. Run `lake env leanchecker` sequentially per submodule (skip the empty root
  module `BotgeTheoremLean`).
- LaTeX: follow `docs/latex/botge-spec.sty` and the exact 9-line deterministic preamble required by
  `scripts/botge_dev/quality/latex.py`. **Every theorem (`\begin{theorem}`) in
  `theorem/docs/botge-theorem.tex` must begin on its own page** (insert `\clearpage` before each
  theorem, or before its opening `\section` when that theorem starts the section). Compile with
  `TEXINPUTS=docs/latex:` and verify dark (`\BotgeDarkMode=1`, checked-in `botge-theorem.pdf`),
  light (`\BotgeDarkMode=0`), and Christmas Edition (`\BotgeChristmasMode=1`, checked-in
  `botge-theorem-christmas.pdf`) builds with zero warnings, overfull/underfull boxes, unused labels,
  or unused citations.
