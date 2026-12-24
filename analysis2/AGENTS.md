# Analysis Book Two proof guidance

These rules add to the [root guidance](../AGENTS.md) and mirror the
[PQC baseline](../pqc/AGENTS.md). There is **no Python sidecar, no Rust crate, no Discord command,
and no numerical certificate pipeline** here: `analysis2/` is a standalone, pure-abstraction Lean 4
and Mathlib formalization of modern Hodge–Dirac theory, Hilbert complexes, and de Rham cohomology on
`𝕋ⁿ`.

- `analysis2/docs/botge-analysis2.tex` is the specification; keep proofs and theorem statements
  synced with it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` audits every declaration (including
  `private` definitions and theorems) with `trustLevel := 0` and `OLeanLevel.private` and allows
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Lean: exact 5-line MIT license header, `module` + `public import` + `@[expose] public section` on
  every library module, `defaultTargets` library-only (`['BotgeAnalysis2Lean']`), docstrings on all
  public `def`/`abbrev`/`structure` declarations (`docBlame`), `warningAsError = true`, line length
  ≤ 100 columns, and file length ≤ 1,500 lines.
- Always `cd analysis2/proofs/lean` before invoking `lake` or `lean` so `elan` selects the pinned
  `lean-toolchain`. Run `lake env leanchecker` sequentially per submodule (skip the empty root
  module `BotgeAnalysis2Lean`).
- LaTeX: follow `docs/latex/botge-spec.sty` and the exact 9-line deterministic preamble required by
  `scripts/botge_dev/quality/latex.py`. Compile with `TEXINPUTS=docs/latex:` and verify both dark
  (`\BotgeDarkMode=1`, checked-in PDF) and light (`\BotgeDarkMode=0`) modes with zero warnings,
  overfull/underfull boxes, unused labels, or unused citations.
