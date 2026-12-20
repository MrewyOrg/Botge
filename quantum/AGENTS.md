# Quantum guidance

These rules add to the [root guidance](../AGENTS.md); the
[quantum guide](../docs/src/content/docs/science/quantum.md) owns setup and
`botge-dev proofs quantum`, and the [Lean audit](../.agents/references/lean/AUDIT.md) records full
`.tex` theorem traceability, `spec.json` parity, and scope notes.

- `quantum/docs/botge-quantum.tex` is the specification; change proofs and code to match it.
- Zero backdoors: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
  `set_option`, or `#print axioms`. `lake exe audit_axioms --write-owned` reports only `propext`,
  `Classical.choice`, and `Quot.sound`; per-module `leanchecker` and 5-kernel `--paranoid` replay
  validate every module; `BotgeLean/ExportSpec.lean` exports `quantum/proofs/spec.json`
  byte-for-byte (embedded via `include_str!` in `crates/botge-quantum` for Miri parity). Reuse
  Mathlib lemmas instead of re-proving them.
- Witness enclosures: keep precomputed $2^{-80}$ fixed-point enclosures in `BotgeLean/CertData.lean`
  (`certIv`) and literal transcendental bounds in `FixedInterval.lean` so `CertKernel`,
  `CertExtrema*`, and `CertProfile*` decide cleanly without call-by-name thunk duplication.
- The spectral master theorem (`thm:spectral`) prepares the fractional translation of a Bell state.
  Its corollaries are maximal entanglement (Schmidt rank `N_min`) and the Fejér law
  `P = q_s(d) / N_max`. The schedule is `s_L = (L + 9) / 40`. `Q` is Mathlib's DFT up to
  normalization and output-wire bit reversal, with no SWAP gates.
- Part I elevation (`15` audited `BotgeLean.Paper` labels) adds `WeylHeisenberg.lean`,
  `BellTsirelson.lean`, `FejerAnalysis.lean`, and `RejectionMoments.lean`, plus Base-profile Q#
  witnesses (`ApplyClock`, `ApplyShift`, `PrepareGeneralizedBell`, `MeasureLevelOverlap`,
  `SampleSpectralBellCHSH`) validated by Base QIR gate tallies and independent NumPy unitary replay.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml` (not `moreLeanArgs`, which
  the editor ignores), keep `defaultTargets` library-only (`['BotgeLean']`), write lint options with
  an unquoted `weak.` prefix, and regenerate imports with `#min_imports` after edits.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
