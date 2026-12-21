# Chemistry guidance

These rules add to the [root guidance](../AGENTS.md); the
[chemistry guide](../docs/src/content/docs/science/chemistry.md) owns setup and
`botge-dev proofs chemistry`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records
linter settings, `--paranoid` multi-kernel verification, and `spec.json` parity.

- `chemistry/docs/botge-chemistry.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate all 10 `BotgeChemLean` modules (307 theorems, 167 definitions, 23 `.tex` labels across
  Part I and Part II); `BotgeChemLean/ExportSpec.lean` exports `chemistry/proofs/spec.json`
  byte-for-byte (embedded via `include_str!` in `crates/botge-chemistry` for Miri parity). Reuse
  Mathlib lemmas instead of re-proving them.
- Reaction model & certificate: keep the 32-substrate organic atlas, 8 heavy-atom-balanced SMARTS
  templates, pool projection bounds (`base_pool_size >= 3` avoidance), symmetric Streitwieser
  Hückel-4 parameters and closed-form Jacobi spectrum (`huckel_spectrum`), exact `product_ihd` and
  `(delta_rings, delta_pi)` deltas, pure RDKit Cairo `320×160` Hückel strip
  (`render_chemistry_reaction_png` with 3-arg `render_reaction_png` wrapper), and exhaustive
  5,120-triple RDKit certificate (`332` reactive / `4,788` non-reactive, 7-element + Nitrogen Rule +
  IHD) plus `1..=12` Grover-5 coverage synchronized across Rust, Python, Lean, and `.tex`.
- Lean: set the license header and `[leanOptions]` (including `weak.linter.unreachableTactic` and
  `weak.linter.unnecessarySeqFocus`) in `lakefile.toml`, keep `defaultTargets` library-only
  (`['BotgeChemLean']`), write lint options with an unquoted `weak.` prefix, and regenerate imports
  with `#min_imports` after edits.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
