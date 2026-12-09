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
     unitary `U`, that the coefficients read from its diagonal are `N^{-1/2}`, and that it has a
     right inverse, so the Schmidt rank is `N_min`. The wide slack `|+⟩^{⊗Δ}` is a product factor
     and is stated in the module doc, not proved.
   - `thm_qft_dft` holds up to the output-wire relabeling `bitrev`, which is not a SWAP layer.
   - The acceptance minimum, floor `0.307495`, depth at most 29 and at most 79 gates over all 414
     configurations are proved outside Lean by interval arithmetic in
     `quantum/proofs/certificate/tests/certificate_414.rs`, and `tests/lean_identities.rs` checks
     the simulated Born law against the Fejér kernel and the Fourier matrix on small registers. The
     other decimals printed in the `.tex` are proved to round to their printed digits by mpmath
     interval arithmetic in `scripts/botge_dev/proofs/quantum_tex.py`.
7. **Retired names:** `psiTwoByTwoCircuit`, `psiTwoByTwoClosed`, `msbCorr` and the `thm_3_*` /
   `cor_3_*` theorems belonged to the Ising-Rx proofs and no longer exist.
8. **`docPrime`:** Mathlib disables it upstream (mathlib4#20560); Botge does not enable it.

## Statement fidelity

Each `texLabels` entry in `AuditAxioms.lean` names the theorems that formalize one `.tex` label, and
`quantum_tex.py` fails when a label has no owner. Read against the spectral Bell `.tex`
(2026-12-09):

- `def:spectral-bell`: `def_spectral_bell` proves the `N` weights `1/N` are positive and sum to one.
- `thm:qft-dft`: `thm_qft_dft` and `dft_delta` give the rotation-form Fourier entries through
  `ZMod.dft`, up to `bitrev` on the output wire.
- `prop:compile`: `prop_compile` and `prop_compile_sharp` give `n_max + n_min² + 3 n_min` gates and
  depth `4 n_min + 1`, with the maxima 79 and 29 attained at `(9, 7)`.
- `thm:spectral`: `thm_spectral_geom` (and `thm_spectral_form`) is the geometric form of
  `eq:dirichlet`.
- `cor:entanglement`: `cor_entanglement` (narrow reduction `I/N`, coefficients `N^{-1/2}`, right
  inverse) and `cor_entanglement_entropy` (`n` bits).
- `cor:sampling`: `cor_sampling` proves the Fejér weight is nonnegative; its normalization is
  checked by SymPy and the certificate.
- `prop:budget`: the `prop_4_1_*` theorems and `mem_admissibleTriples` give the widths and the
  414-element admissible domain.
- `thm:rejection` and `prop:certificate`: `thm_rejection`, `thm_rejection_schedule`, `q0_gt_sinc`
  and `prop_certificate` give the `sin y < y` step of the acceptance floor.
- `def:order` and `rem:operations`: `def_order` and `rem_operations` fix the hash-then-identifier
  pool order and the ASCII-only bearer comparison of Appendix A.
