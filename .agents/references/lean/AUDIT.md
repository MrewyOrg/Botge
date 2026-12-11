# Lean 4 and Mathlib baseline audit

Reviewed 2026-11-26 against the [pinned Lean guides and linter specs](README.md). Scope:
[`quantum/proofs/lean`](../../../quantum/proofs/lean) (`lakefile.toml`, `BotgeLean/*.lean`,
`audit_axioms`), [`proofs/quantum.py`](../../../scripts/botge_dev/proofs/quantum.py),
[`.editorconfig`](../../../.editorconfig) and the Lean settings in
[`.vscode/settings.json`](../../../.vscode/settings.json).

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
     configurations are proved natively inside Lean (`CertKernel`, `CertExtrema*`, `CertProfile*`)
     via `2⁻⁸⁰` fixed-point interval arithmetic checked with kernel `decide` (`tab:evaluated` rows,
     42 kernels, 414 triples), and emitted as `quantum/proofs/spec.json` by
     `BotgeLean/ExportSpec.lean`. `scripts/botge_dev/proofs/quantum_tex.py` independently
     cross-checks all printed bounds and `spec.json` consistency.
7. **Retired names:** The 92 generated/obsolete slice files (`Angles*`, `Kernel*`, `Quad*`, `Rect*`,
   `Pair*`, `Shift38`, `MinPair`, `Table`, `Entropy13`/`23`/`38`/`43`/`W2`) and 19 `generate_*.py`
   scripts were retired and replaced by unified reflection proofs in `CertKernel`, `CertExtrema*`,
   `CertProfile*`, `Analytic`, and `Paper`. `psiTwoByTwoCircuit`, `psiTwoByTwoClosed`, `msbCorr` and
   the `thm_3_*` / `cor_3_*` theorems belonged to the Ising-Rx proofs and no longer exist.
8. **Linter discipline:** `lakefile.toml` enables `warningAsError = true`,
   `weak.linter.unreachableTactic = true`, and `weak.linter.unnecessarySeqFocus = true`. `docPrime`
   remains disabled upstream in Mathlib (mathlib4#20560).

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
