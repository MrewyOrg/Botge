# Quantum guidance

These rules add to the [root guidance](../AGENTS.md); the [quantum guide](README.md) owns setup and
`botge-dev proofs quantum`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records scope
gaps.

- `quantum/docs/botge-quantum.tex` is the specification; change proofs and code to match it.
- No `sorry` or custom axioms: `lake exe audit_axioms` reports only `propext`, `Classical.choice`
  and `Quot.sound`. Reuse Mathlib lemmas instead of re-proving them.
- The spectral master theorem (`thm:spectral`) prepares the fractional translation of a Bell state.
  Its corollaries are maximal entanglement (Schmidt rank `N_min`) and the Fejér law
  `P = q_s(d) / N_max`. The schedule is `s_L = (L + 9) / 40`. `Q` is Mathlib's DFT up to
  normalization and output-wire bit reversal, with no SWAP gates.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml` (not `moreLeanArgs`, which
  the editor ignores), write lint options with an unquoted `weak.` prefix, and regenerate imports
  with `#min_imports` after edits.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
