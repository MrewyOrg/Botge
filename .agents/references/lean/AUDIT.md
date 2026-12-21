# Lean 4 and Mathlib baseline audit

Reviewed 2026-11-26 (and expanded 2026-12-14 across all four Lean suites) against the
[pinned Lean guides and linter specs](README.md). Scope: [`proofs/lean`](../../../proofs/lean),
[`quantum/proofs/lean`](../../../quantum/proofs/lean),
[`chemistry/proofs/lean`](../../../chemistry/proofs/lean), and
[`analysis/proofs/lean`](../../../analysis/proofs/lean), their `Botge*Lean` libraries,
`audit_axioms`, `ExportSpec`, [`scripts/botge_dev/proofs/`](../../../scripts/botge_dev/proofs),
[`.editorconfig`](../../../.editorconfig), and the Lean settings in
[`.vscode/settings.json`](../../../.vscode/settings.json).

## Suite inventory

| Suite     | Root library        | Spec / trace parity          | Audited scope      | CI      |
| --------- | ------------------- | ---------------------------- | ------------------ | ------- |
| Core      | `BotgeCoreLean`     | Conformance + catalog        | 26 milestones      | Always  |
| Quantum   | `BotgeLean`         | `quantum/proofs/spec.json`   | 24 .tex + Cert*    | Full CI |
| Chemistry | `BotgeChemLean`     | `chemistry/proofs/spec.json` | 23 .tex (307 thms) | Full CI |
| Analysis  | `BotgeAnalysisLean` | `analysis/proofs/spec.json`  | 35 .tex + SU3*Data | Full CI |
| Robotics  | `BotgeRoboticsLean` | `robotics/proofs/spec.json`  | 14 .tex            | Full CI |

Full CI (`--paranoid` on Mathlib suites) runs on `main` release PRs, the weekly Sunday schedule, and
manual `workflow_dispatch`.

## Review matrix

- **Lake options** ([Mathlib `lakefile.lean`](../cache/lean-mathlib-lakefile.lean),
  [Lake reference](../cache/lean-core-lake-README.md)): `lakefile.toml` mirrors `mathlibLeanOptions`
  (`autoImplicit = false`, `pp.unicode.fun`, `maxSynthPendingDepth = 3`) and adds
  `relaxedAutoImplicit = false` and `warningAsError = true`, so every linter warning fails the
  build. Linter options use the `weak.` prefix, as Mathlib's own `lakefile.lean` does, because the
  linters are defined in Mathlib rather than core.
- **Standard linter set** ([`Mathlib/Init.lean`](../cache/lean-mathlib-Init.lean)):
  `weak.linter.mathlibStandardSet` enables `flexible`, `hashCommand`, `style.header`, `cdot`,
  `docString`, `dollarSyntax`, `emptyLine`, `lambdaSyntax`, `longLine`, `longFile`, `multiGoal`,
  `missingEnd`, `setOption`, `show`, `whitespace` and the unused-instance linters. The lakefile also
  sets `style.header`, `longLine`, `longFile = 1500`, `unusedVariables`, `unusedTactic`,
  `dupNamespace` and `style.nameCheck` explicitly.
- **Header** ([Header linter](../cache/lean-mathlib-linter-Header.lean)): every module starts with
  the copyright block, `module`, imports, then a `/-! … -/` module doc. Mathlib does not import
  `Mathlib.Tactic` or `Lake`.
- **Imports** ([MinImports](../cache/lean-mathlib-linter-MinImports.lean)): each module carries the
  exact set `#min_imports` reported against targeted Mathlib domain and tactic imports instead of
  `import Mathlib`, computed in dependency order. Some reported modules, such as
  `Mathlib.Tactic.ReduceModChar`, supply the simp sets or simprocs that `simp`, `ring_nf` and
  `norm_num` used.
- **Naming and style** ([naming](../cache/lean-community-naming.md),
  [style](../cache/lean-community-style.md),
  [Style linters](../cache/lean-mathlib-linter-Style.lean)): theorems are `snake_case` and keep the
  `.tex` label (`thm_qft_dft`, `cor_entanglement`), definitions are `lowerCamelCase`
  (`narrowReduction`, `gateCount`), modules are `UpperCamelCase`, and lines are at most 100 columns.
- **Documentation** ([doc style](../cache/lean-community-doc.md),
  [DocString linter](../cache/lean-mathlib-linter-DocString.lean),
  [Lint](../cache/lean-mathlib-linter-Lint.lean)): every definition, structure and public theorem
  has a docstring; `lake lint` runs Batteries' [`runLinter`](../cache/lean-batteries-runLinter.lean)
  (`docBlame` checks definitions, plus `defsWithUnderscore`, `dupNamespace` and simp-normal-form
  checks).
- **Axioms** ([`Lean.collectAxioms`](../cache/lean-core-CollectAxioms.lean),
  [HashCommandLinter](../cache/lean-mathlib-linter-HashCommandLinter.lean)): `lake exe audit_axioms`
  loads `BotgeLean` with `importAll := true`, `trustLevel := 0` and `.private` /
  `setExporting false`, checks every theorem and definition (`.defnInfo`/`.opaqueInfo`) including
  `private` declarations, fails on anything outside `propext`, `Classical.choice` and `Quot.sound`,
  fails on any `axiom` declaration or orphan `.lean` module under `BotgeLean/`, and checks `.tex`
  label theorem ownership (`isOwned`).
- **Formatting** ([style](../cache/lean-community-style.md),
  [TextBased](../cache/lean-mathlib-linter-TextBased.lean)): Lean has no maintained formatter.
  `.editorconfig` `[*.lean]` sets two-space indentation and 100 columns. `botge-dev proofs quantum`
  repeats Mathlib's text checks (LF only, no trailing whitespace or tabs, at most 100 columns),
  because `lake exe lint-style` is internal to Mathlib.
- **VS Code** ([`package.json`](../cache/lean-vscode-package.json)): the `lean4.*` keys in
  `.vscode/settings.json` exist in the pinned schema (the schema has no telemetry or update
  setting). `[lean4]` disables format-on-save and format-on-paste, sets a ruler at 100, two-space
  tabs and no word wrap. `**/.lake/**` is excluded from watching and search, and the Lake output and
  manifest are read-only.

## Discrepancies found and resolved

1. **Header license:** the Header linter requires Mathlib's Apache 2.0 line by default. Botge is MIT
   (`LICENSE.txt`), so `weak.linter.style.header.license` is set to the `LICENSE.txt` MIT line in
   `[leanOptions]`, which reaches both builds and the language server (`moreLeanArgs` reaches builds
   only). TOML cannot give `weak.linter.style.header` both a value and a child key, so that key is
   left out; the `mathlibStandardSet` already enables the linter.
2. **Contribution guides moved:** the `templates/contribute/*.html` files of
   `leanprover-community.github.io` are redirect stubs. The pinned sources are the Markdown guides
   in `leanprover-community/mathlib-landing`.
3. **`#print axioms`:** the scratch audit printed axioms with `#print axioms`, which the
   hash-command linter rejects under `warningAsError`. `audit_axioms` replaces it. A probe module
   declaring an axiom made the audit exit with status 1 and name both the axiom and its dependent
   theorem.
4. **Spectral Bell rewrite (#371, 2026-12-09):** the Ising-Rx circuit and its modules (`Circuit`,
   `Correlations`, `Entanglement`, `Information`, `Kernel`, `MsbCorrelation`, `Qubit`, `TwoByTwo`,
   `TwoByTwoCircuit`, `BitwiseCorr`, `Washout`) were removed with the circuit. The
   Lindemann–Weierstrass and schedule-distance arguments they needed are gone too: the spectral Bell
   schedule `s_L = (L + 9) / 40` is rational, and `thm_rejection_schedule` keeps it in `[1/4, 3/8]`.
5. **Reuse before proof:** the formalization uses Mathlib's `ZMod.dft` (`thm_qft_dft`),
   `geom_sum_eq` (`thm_spectral_geom`), `Matrix.unitaryGroup` (`cor_entanglement`), `Real.log_pow`
   and `Real.sin_lt` (`thm_rejection`) instead of restating them.
6. **Scope notes:**
   - `cor_entanglement` proves that the narrow reduction of `N^{-1/2} ∑_k |k⟩ ⊗ U|k⟩` is `I/N` for
     unitary `U`, that the coefficients read from its diagonal are `N^{-1/2}`, that it has a right
     inverse (Schmidt rank `N_min`), and that its von Neumann entropy is `n_min` bits. The wide
     slack `|+⟩^{⊗Δ}` is a product factor stated in the module doc.
   - `thm_qft_dft` holds up to the output-wire relabeling `bitrev`, which is not a SWAP layer.
   - The acceptance minimum, floor `0.307495`, depth at most 29, and at most 79 gates over all 414
     configurations are proved natively inside Lean (`CertData`, `CertKernel`, `CertExtrema*`,
     `CertProfile*`) via `2⁻⁸⁰` fixed-point witness enclosures checked with kernel `decide`
     (`tab:evaluated` rows, 42 kernels, 414 triples), and emitted as `quantum/proofs/spec.json` by
     `BotgeLean/ExportSpec.lean`. `scripts/botge_dev/proofs/quantum_tex.py` independently
     cross-checks all printed bounds and `spec.json` consistency.
7. **Retired names:** The 92 generated/obsolete slice files (`Angles*`, `Kernel*`, `Quad*`, `Rect*`,
   `Pair*`, `Shift38`, `MinPair`, `Table`, `Entropy13`/`23`/`38`/`43`/`W2`) and 19 `generate_*.py`
   scripts were retired and replaced by unified reflection proofs in `CertKernel`, `CertExtrema*`,
   `CertProfile*`, `Analytic`, and `Paper`. `psiTwoByTwoCircuit`, `psiTwoByTwoClosed`, `msbCorr` and
   the `thm_3_*` / `cor_3_*` theorems belonged to the Ising-Rx proofs and no longer exist.
8. **Linter discipline & package parity (2026-12-14):** All four `lakefile.toml` manifests set
   library-only `defaultTargets` (`BotgeCoreLean`, `BotgeLean`, `BotgeChemLean`,
   `BotgeAnalysisLean`) so `lake build` compiles libraries without building `audit_axioms`
   (`import Lean`). `proofs/lean/lakefile.toml` enables core linters (`linter.unusedVariables`,
   `linter.unusedSimpArgs`, `linter.unnecessarySimpa`, `linter.constructorNameAsVariable`) and keeps
   `supportInterpreter = true` only on `audit_axioms`. `chemistry/proofs/lean` matches Quantum and
   Analysis with `weak.linter.unreachableTactic = true`, `weak.linter.unnecessarySeqFocus = true`,
   memoized `collectCached` in `AuditAxioms.lean`, and `BotgeChemLean.ExportSpec` generating
   [`chemistry/proofs/spec.json`](../../../chemistry/proofs/spec.json) (verified in Rust and
   Python). `docPrime` remains disabled upstream in Mathlib (mathlib4#20560).
9. **Multi-kernel `--paranoid` replay (2026-12-14):** All four `AuditAxioms.lean` binaries support
   `--write-owned PATH` to emit sorted non-private owned declarations after checking that every
   milestone / `texLabels` theorem is present. `botge-dev proofs <suite> --paranoid` runs
   single-pass `audit_axioms --write-owned`, verifies in pure Python
   (`scripts/botge_dev/proofs/common.py`) that all `spec.json` required theorems appear in both
   `owned.txt` and `export.ndjson` `'thm'` records and use no unsafe/non-standard axioms, runs
   `leanexport <RootLib> -- <owned_decls...>` once (pruning unimported Mathlib and
   `Init.Prelude.sorryAx`), and replays all five bundled Lean `v4.36.0` kernels
   (`leanchecker-paranoid`, `lean4lean`, `con-leche --verified --jobs=min(cpus,4)`,
   `con-ron --verified --jobs=min(cpus,4)`, and single-threaded `nanoda_bin`; `--skip-nanoda` skips
   `nanoda_bin`). Recorded local benchmarks:
   - **Core** (`BotgeCoreLean`, 380 decls, 9.3 MiB): `leanexport` 0.4s, `leanchecker-paranoid` 0.6s,
     `lean4lean` 0.6s, `con-leche` 1.1s, `con-ron` 1.3s, `nanoda_bin` 0.2s.
   - **Chemistry** (`BotgeChemLean`, 49 decls, 6.9 MiB): `leanexport` 1.2s, `leanchecker-paranoid`
     0.9s, `lean4lean` 1.0s, `con-leche` 1.5s, `con-ron` 1.7s, `nanoda_bin` 0.7s.
   - **Quantum** (`BotgeLean`, 897 decls, 195.1 MiB, with `CertData.lean` witness enclosures):
     `leanexport` 7.0s, `leanchecker-paranoid` 121.6s, `lean4lean` 123.2s, `con-leche` 62.8s,
     `con-ron` 43.4s, `nanoda_bin` 66.8s (11m15s total including symbolic/Rust/TeX, down from 35m21s
     Lean-only before `CertData.lean`).
   - **Analysis** (`BotgeAnalysisLean`, 2872 decls, 803.5 MiB): `leanexport` 27.8s,
     `leanchecker-paranoid` 105.3s, `lean4lean` 112.0s, `con-leche` 55.2s, `con-ron` 43.4s,
     `nanoda_bin` 52.8s (16m56s total).

## Statement fidelity

Each `texLabels` entry in `AuditAxioms.lean` maps one `.tex` label to its consolidated theorem in
`BotgeLean.Paper` (verified against `quantum/proofs/spec.json` and
`quantum/docs/botge-quantum.tex`):

- `def:spectral-bell`: `BotgeLean.Paper.def_spectral_bell` proves the `N` weights `1/N` are positive
  and sum to one.
- `thm:qft-dft`: `BotgeLean.Paper.thm_qft_dft` gives the rotation-form Fourier entries through
  `ZMod.dft`, up to `bitrev` on the output wire, plus `dft_delta`.
- `prop:compile`: `BotgeLean.Paper.prop_compile` gives the gate count `n_max + n_min² + 3 n_min`,
  canonical depth `4 n_min + 1`, non-commutation depth lower bound via `LegalSchedule` /
  `legalSchedule_depth_ge`, and maxima `79` / `29` at `(9, 7)`.
- `thm:spectral`: `BotgeLean.Paper.thm_spectral` gives both the geometric series identity and
  `eq:dirichlet`.
- `cor:entanglement`: `BotgeLean.Paper.cor_entanglement` gives narrow reduction `I/N`, coefficients
  `N^{-1/2}`, right inverse, and `n_min`-bit von Neumann entropy.
- `cor:sampling`: `BotgeLean.Paper.cor_sampling` gives Fejér kernel identity, shift invariance,
  uniform base/overlay marginals, probability normalization, conditional entropy, mutual
  information, minimum cell mass, and existence of the minimum cell.
- `prop:budget`: `BotgeLean.Paper.prop_budget` gives qubit register widths and the exact 414-element
  admissible triple domain.
- `thm:rejection`: `BotgeLean.Paper.thm_rejection` gives acceptance lower bound, `1 / p_A < 3.2521`
  (and full-register `≥ 1/2` and `= 1`), `tsum` expected-draw law `1 / p`, and worst-case schedule
  bounds `≤ 29` depth / `≤ 79` gates.
- `prop:certificate`: `BotgeLean.Paper.prop_certificate` gives the pure-Lean `2⁻⁸⁰` fixed-point
  certificate across all 42 kernels, all 414 triples, and all `tab:evaluated` profile rows.
- `def:order`: `BotgeLean.Paper.def_order` fixes the hash-then-identifier strict linear order
  (`orderKey_injective`, `Prod.Lex`).
- `rem:operations`: `BotgeLean.Paper.rem_operations` proves label-independence of `orderKey` and
  ASCII-only bearer comparison of Appendix A.
- `thm:weyl-heisenberg`: `BotgeLean.Paper.thm_weyl_heisenberg` proves clock/shift unitarity and
  order `N`, Weyl commutation, Fourier intertwining, generalized Bell orthonormality/completeness,
  shift-group generator derivative, and exact inter-level state fidelity (`WeylHeisenberg.lean`).
- `thm:bell-tsirelson`: `BotgeLean.Paper.thm_bell_tsirelson` proves the classical LHV bound,
  denominator-free Tsirelson SOS, Landau identity, commuting bound, exact `2√2` saturation with
  no-signaling on `|Ψ_s⟩`, and `Z`-dephased separable separation (`BellTsirelson.lean`).
- `thm:fejer-analysis`: `BotgeLean.Paper.thm_fejer_analysis` proves the wrapped-triangle
  characteristic function, Parseval collision sum and closed-form `H₂(O|B)`, uniform `O(N⁻²)`
  continuum bound, symmetries, lobe ordering, Jordan tail, Rényi-`α` spectrum, and strict gap
  (`FejerAnalysis.lean`).
- `thm:rejection-moments`: `BotgeLean.Paper.thm_rejection_moments` proves the rejection PGF, second
  moment, variance, exponential tail, and sharper three-lobe quadrant floor `> 0.374` for `N ≥ 4`
  (`RejectionMoments.lean`).
- `thm:metaplectic`: `BotgeLean.Paper.thm_metaplectic` proves unitarity and clock/shift conjugation
  for `S`, half-Gauss sum, braid relation `(F S)³ = e^{iπ/4} I_N`, and projective `SL₂(ℤ/Nℤ)`
  Weyl–Heisenberg covariance (`MetaplecticClifford.lean`).
- `thm:talbot-gauss`: `BotgeLean.Paper.thm_talbot_gauss` proves `quadProp` group/periodicity/shift
  laws (`U_quad(1/2) = X^{N/2}`), two-step Gauss-sum decimation, base cases `G(p, 4)`/`G(p, 8)`,
  closed form, modulus squared, and power-of-two Landsberg–Schaar reciprocity
  (`QuadraticGauss.lean`).
- `thm:talbot-revival`: `BotgeLean.Paper.thm_talbot_revival` proves normalization, universal
  time-reversal reflection/echo symmetry, dyadic zero leakage and uniformity (`PR₂ = 4^r`,
  `H₂ = 2r`, flat Rényi-`α`), MUB flatness, Talbot–Bell maximal entanglement and `I(B;O) = n - r`,
  entropic uncertainty range, Faulhaber variance, and Mandelstam–Tamm speed limit
  (`TalbotRevival.lean`).
- `thm:talbot-circuit`: `BotgeLean.Paper.thm_talbot_circuit` proves zero-ancilla binary-expansion
  compilation, localized-start `Q|0⟩`, optimal `K_n` round-robin parallel depth (`3` at `n = 4`),
  dyadic gate cancellation, exact `n = 4` logical/Base QIR counts, and Hoeffding upper-tail bound
  (`TalbotCircuit.lean`).
- `prop:talbot-certificate`: `BotgeLean.Paper.prop_talbot_certificate` proves three exact
  antipodal-cancellation zero sites (`(1/3, 8)`, `(1/5, 8)`, `(1/10, 0)`) and kernel-checked `2⁻⁸⁰`
  `PR₂`/`H₂` enclosures at `τ ∈ {1/3, 1/5, 1/7, 1/10}`, `N = 16` (`CertTalbot.lean`).
- `thm:quad-ghz`: `BotgeLean.Paper.thm_quad_ghz` proves the 3-Fejér factorization and uniform
  `2^{-n_max}` wide marginal of the 4-party Spectral GHZ state plus the `2(n_b + n_o) ≤ 16` qubit
  budget (`QuadGHZ.lean`).
- `thm:qaoa-schedule`: `BotgeLean.Paper.thm_qaoa_schedule` proves depth-1 GM-QAOA-1 probability
  normalization, the universal improvement bound `E[C] ≤ c̄ - (15/64) Var(C)` at `γ = 3/4`,
  `β = -π/2`, and zero-ancilla Gray-code Walsh–Hadamard gate counts (`QaoaSchedule.lean`).
- `thm:grover-mask`: `BotgeLean.Paper.thm_grover_mask` proves the 5-qubit Grover rotation
  recurrence, Chebyshev hit-probability polynomials for `k ≤ 4`, exact `P₁(8/32) = 1`, chemistry
  floor `≥ 63/100` on `1..=12`, universal floor `≥ 7/16` on `1..=32`, and Base QIR gate counts
  (`GroverMask.lean`).
- `thm:huckel-trotter`: `BotgeLean.Paper.thm_huckel_trotter` proves the 4-qubit half-filled subspace
  size `6`, exact particle-number invariance under nearest-neighbor XY hopping on `Fin 16`, exact
  1,3-butadiene characteristic factorization with delocalization energy `2√5 - 4 > 0`, and Base QIR
  gate counts (`HuckelTrotter.lean`).
- `thm:chem-grover-coverage` (`BotgeChemLean`): proves by kernel `decide` that every substrate in
  the 32-row atlas has `1 ≤ popcount ≤ 12` under `auto`, all four explicit condition bitmasks are
  pairwise disjoint per row, `auto` is symmetric, and the ordered-pair total equals `166`
  (`QuantumChemistry.lean`).
- **Part II (`BotgeChemLean`, 2026-12-21):** adds 15 `.tex` labels across five modules (307
  theorems, 167 definitions, 23 `.tex` labels total, `Paper.lean` registry):
  - `MolecularGraph.lean`: `thm:nitrogen-rule`, `thm:ihd-cyclomatic`, `thm:reaction-ihd`, and
    `prop:atlas-topology` (7-element handshaking, `IHD = β₁ + Π`, `ΔIHD`, and all 32 substrates).
  - `ReactionNetwork.lean`: `thm:compat-components` (`(20, 8, 4)`, diameter 5),
    `thm:bipartite-regimes` (`heat`/`acid`/`palladium` 2-colorable vs `base` self-loops on
    `18, 19`), `thm:stoich-nullspace` (rank 4 / nullity 3 over `ℚ`), and `thm:atlas-grover-hit` (min
    `27/32`, degree-8 exact `1`, uniform mean `4010665/4194304`).
  - `HuckelTheory.lean`: `thm:coulson-rushbrooke`, `thm:polyene-spectrum`, `thm:huckel-4n2`,
    `thm:fock16-conservation` (`16 × 16` `[N, H(α, β)] = 0`), and `thm:gershgorin-trotter`.
  - `ProjectionTheory.lean`: `thm:proj-single` and `thm:proj-two` (exact pushforward fiber
    cardinalities, `d_TV ≤ k / M_b`, and collision probabilities).
