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
- Part I, II, III & Grover/Hückel (`24` audited `BotgeLean.Paper` labels) include Part I
  (`WeylHeisenberg.lean`, `BellTsirelson.lean`, `FejerAnalysis.lean`, `RejectionMoments.lean`), Part
  II Talbot & metaplectic proofs (`MetaplecticClifford.lean`, `QuadraticGauss.lean`,
  `TalbotRevival.lean`, `TalbotCircuit.lean`, `CertTalbot.lean`), Part III 4-party Spectral GHZ and
  depth-1 GM-QAOA-1 proofs (`QuadGHZ.lean`, `QaoaSchedule.lean`), and 5-qubit Grover / 4-site
  Trotterized Hückel proofs (`GroverMask.lean`, `HuckelTrotter.lean`), Base-profile Q# witnesses and
  branchless `SampleTalbot2D`, `EntangleQuad`, `SampleQaoaSchedule`, `SampleGroverMask5`, and
  `SampleHuckel4` validated by Base QIR gate tallies and independent NumPy unitary replay, and
  `tab:talbot-evaluated`.
- `pillow` and `numpy` live strictly inside `quantum/depict.py` — never imported by Q# sampling
  logic in `quantum/server.py` — preserving the zero-classical-fallback HTTP `503` boundary.
- Lean: set the license header through `[leanOptions]` in `lakefile.toml` (not `moreLeanArgs`, which
  the editor ignores), keep `defaultTargets` library-only (`['BotgeLean']`), write lint options with
  an unquoted `weak.` prefix, and regenerate imports with `#min_imports` after edits.
- The sidecar stays CPU-only and free to run (see the
  [cost policy](../docs/src/content/docs/hosting/production-contracts.md#cost-policy)).
