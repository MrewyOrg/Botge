# Orbital guidance

These rules add to the [root guidance](../AGENTS.md); the
[orbital guide](../docs/src/content/docs/science/orbital.md) owns setup and
`botge-dev proofs orbital`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records linter
settings, `--paranoid` multi-kernel verification, and benchmarks.

- `orbital/docs/botge-orbital.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate the 18 `.tex` labels; `BotgeOrbitalLean/ExportSpec.lean` exports
  `orbital/proofs/spec.json`. Reuse Mathlib lemmas instead of re-proving them.
- The certified surface is the chaotic planar three-body problem (`G = 1`) with zero softening via
  Mikkola–Tanikawa LogH Yoshida-4 integration: Jacobi reduction, Lagrange–Jacobi virial identity,
  Sundman inequality and 1912 non-collision theorem, Gascheau–Routh 4×4 stability/instability,
  Levi-Civita binary regularization, symplectic canonical form, Montgomery shape sphere and Saari
  identity, and variational tangent-flow Liouville preservation. Embed `spec.json` via
  `include_str!` in Rust so Miri does no host file I/O.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml`, keep `defaultTargets`
  library-only (`['BotgeOrbitalLean']`), and write lint options with an unquoted `weak.` prefix.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
