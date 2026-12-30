# Quantum Book Two proof guidance

These rules add to the [root guidance](../AGENTS.md) and mirror
[Analysis Book Three](../analysis3/AGENTS.md). There is **no Python sidecar, no Rust crate, no
Discord command, and no numerical certificate pipeline** here: `quantum2/` is a standalone,
pure-abstraction Lean 4 and Mathlib formalization of spectral theory, phase-space quantum mechanics,
and semiclassical analysis on `ℝⁿ` and abstract complex Hilbert space `ℋ`.

- `quantum2/docs/botge-quantum2.tex` is the formal specification synced 1-to-1 with
  `AuditAxioms.lean` and `spec.json` (checked by `scripts/botge_dev/proofs/quantum2_tex.py`). Run
  `.venv/bin/botge-dev proofs quantum2` after changes.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` audits every declaration (including
  `private` definitions and theorems) with `trustLevel := 0` and `OLeanLevel.private` and allows
  only `propext`, `Classical.choice`, and `Quot.sound`.
- Lean: exact 5-line MIT license header, `module` + `public import` + `@[expose] public section` on
  every library module, `defaultTargets` library-only (`['BotgeQuantum2Lean']`), docstrings on all
  public `def`/`abbrev`/`structure` declarations (`docBlame`), `warningAsError = true`, line length
  ≤ 100 columns, and file length ≤ 1,500 lines.
- Always `cd quantum2/proofs/lean` before invoking `lake` or `lean` so `elan` selects the pinned
  `lean-toolchain`. Run `lake env leanchecker` sequentially per submodule (skip the empty root
  module `BotgeQuantum2Lean`).
- LaTeX: follow `docs/latex/botge-spec.sty` and the exact 9-line deterministic preamble required by
  `scripts/botge_dev/quality/latex.py`. Compile with `TEXINPUTS=docs/latex:` and verify dark
  (`\BotgeDarkMode=1`, checked-in PDF), light (`\BotgeDarkMode=0`), and Christmas modes with zero
  warnings, overfull/underfull boxes, unused labels, or unused citations.
- Lectures: follow `docs/latex/botge-slides.sty` under `quantum2/lectures/` and verify via
  `.venv/bin/botge-dev quality lectures --only quantum2 --audit`.
