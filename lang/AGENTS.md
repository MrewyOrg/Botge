# BotgeLang guidance

These rules add to the [root guidance](../AGENTS.md); the [BotgeLang guide](README.md) owns quick
commands and `.venv/bin/botge-dev proofs lang`.

- `lang/docs/botge-lang.tex` is the specification; change proofs and compiler code to match it.
- Pure Lean 4 (`v4.36.0`, zero Mathlib dependency): keep all library modules total (no
  `partial def`, use structural recursion or explicit fuel) so `lake build` compiles `botge_lang`
  directly.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` reports only `propext`,
  `Classical.choice`, and `Quot.sound`.
- No `let` or `fn` bindings: space-separated terms stack side by side with automatic catalog overlay
  detection, and operators always target one emote (`D_4 × T × C`).
