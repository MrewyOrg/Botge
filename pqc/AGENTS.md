# PQC proof guidance

These rules add to the [root guidance](../AGENTS.md) and mirror the
[analysis baseline](../analysis/AGENTS.md). There is no Python sidecar or container here; runtime
code lives in `crates/botge-pqc` and `crates/botge-control`.

- `pqc/docs/botge-pqc.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate all 15 `.tex` theorems; `BotgePqcLean/ExportSpec.lean` exports `pqc/proofs/spec.json`
  byte-for-byte.
- Lean: set the MIT license header through `[leanOptions]` in `lakefile.toml`, keep `defaultTargets`
  library-only (`['BotgePqcLean']`), use unquoted `weak.` lint options, and keep every line at or
  under 100 columns.
- Symbolic proofs: keep `pqc/proofs/symbolic/verify_pqc_symbolic.py` Ruff `ALL` and Pyright `strict`
  clean with 100% branch coverage via `.venv/bin/botge-dev ci python-coverage`.
