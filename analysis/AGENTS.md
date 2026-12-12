# Analysis guidance

These rules add to the [root guidance](../AGENTS.md); the [analysis guide](README.md) owns setup and
`botge-dev proofs analysis`.

- `analysis/docs/botge-analysis.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms` reports only `propext`,
  `Classical.choice`, and `Quot.sound`. Reuse Mathlib lemmas instead of re-proving them.
- Scope is the 1D harmonic Euclidean path integral with symmetric transfer-kernel action
  $S_N(\phi_1, \dots, \phi_N; x_a, x_b)$, exact Mehler/Green's operators, Cholesky Gaussian bridge
  sampling, and canonical midpoint observable $F[\phi] = \phi(T/2)^2$.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml`, write lint options with
  an unquoted `weak.` prefix, and regenerate imports with `#min_imports` after edits.
- Symbolic proofs & Miri: avoid calling `sp.expand` on unsimplified rational `LUsolve` outputs
  (substitute/cancel first so `verify_analysis_symbolic.py` stays sub-second); embed `spec.json` via
  `include_str!` in Rust tests so Miri isolation does no host file I/O.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
