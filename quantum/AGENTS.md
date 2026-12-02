# Quantum guidance

These rules add to the [root guidance](../AGENTS.md); the [quantum guide](README.md) owns setup and
`botge-dev proofs quantum`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records scope
gaps.

- `quantum/docs/botge-quantum.tex` is the specification; change proofs and code to match it.
- No `sorry` or custom axioms: `lake exe audit_axioms` reports only `propext`, `Classical.choice`
  and `Quot.sound`. Reuse Mathlib lemmas instead of re-proving them.
- Corollary 3.4 gives positive most-significant-bit correlation at every positive width pair for the
  scheduled coupling `u_L = (L + 3)π/19`. For general `0 < u < π/2`, that correlation is positive
  exactly when `η = u N_min/4` is outside `πℤ`.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml` (not `moreLeanArgs`, which
  the editor ignores), write lint options with an unquoted `weak.` prefix, and regenerate imports
  with `#min_imports` after edits.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
