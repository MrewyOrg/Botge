# Robotics guidance

These rules add to the [root guidance](../AGENTS.md); the
[robotics guide](../docs/src/content/docs/science/robotics.md) owns setup and
`botge-dev proofs robotics`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records
linter settings, `--paranoid` multi-kernel verification, and benchmarks.

- `robotics/docs/botge-robotics.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate the 14 `.tex` labels (including `QuantumEnvelope.lean` for `thm:nudged-envelope` and
  `thm:legal-pick-orders`); `BotgeRoboticsLean/ExportSpec.lean` exports `robotics/proofs/spec.json`.
  Reuse Mathlib lemmas instead of re-proving them.
- The certified surface is the 5-DOF compose arm: column and overlay layout, elbow-up inverse
  kinematics, pitch inertia and Coriolis passivity, a PD Lyapunov derivative, and the quintic
  transit clearance. Embed `spec.json` via `include_str!` in Rust so Miri does no host file I/O.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml`, keep `defaultTargets`
  library-only (`['BotgeRoboticsLean']`), and write lint options with an unquoted `weak.` prefix.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
