---
title: Organic Chemistry Emotes
description: 32-substrate RDKit reaction engine, SMARTS templates, and formal proofs.
sidebar:
  order: 3
---

The chemistry sidecar (`chemistry/`, `compose.chemistry.yaml`) powers `/react-emote classical` and
(when paired with the quantum sidecar) `/react-emote quantum` using a CPU-only RDKit bimolecular
reaction engine over a deterministic 32-substrate organic atlas.

## Reaction model

1. **Deterministic atlas mapping**: `crates/botge-chemistry` maps each catalog emote's immutable ID
   to one of 32 organic substrates, powering mutual reactant/condition autocomplete.
2. **Balanced SMARTS templates**: The sidecar evaluates eight heavy-atom-balanced SMARTS reaction
   templates across five conditions (`auto`, `heat`, `acid`, `base`, `palladium`).
3. **Pool projection**: Sanitized products are projected deterministically into the guild's sorted
   `(base, overlay)` emote pools (`base_pool_size` in `2..=1024`, `overlay_pool_size` in `2..=128`),
   with input-reactant avoidance guaranteed whenever `base_pool_size >= 3`.
4. **2D skeletal diagrams & Hückel-4 strip**: Compatible reactions optionally render a dark-mode 2D
   skeletal reaction PNG ($320 \times 120$, $\le 128\text{ KiB}$). Under `/react-emote quantum`, the
   sidecar draws a $320 \times 160$ pure RDKit Cairo PNG appending a 40 px bottom bar strip showing
   the Q#-measured 4-site Hückel π-electron densities ($n_0 \dots n_3$, summing to $2.0$) and the
   closed-form frontier HOMO–LUMO gap (`gap=...`).
5. **Symmetric Streitwieser Hückel parameters & exact topology**: `crates/botge-chemistry` assigns
   heteroatom $(\alpha, \beta)$ values to all 32 substrates, canonicalizes pairs by $(\min(a,b),
   \max(a,b))$ so `huckel_params(a, b) == huckel_params(b, a)` with canonical `[0, 0, 0, 0]` /
   `[1, 1, 1]` on all-carbon dienes, and computes exact 4-site Hückel spectra (`huckel_spectrum`:
   eigenvalues, `homo_lumo_gap`, and `deloc_energy`) via fixed-sweep cyclic Jacobi diagonalization.
   Every reaction caption reports exact product `IHD` and non-zero topological deltas (`ΔR`, `Δπ`).

## HTTP contract & bot integration

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "rdkit-cpu"}`.
- Every other route requires a constant-time `Authorization: Bearer <BOTGE_CHEMISTRY_SECRET>`,
  checked before the body is read, and the sidecar refuses to start without the secret.
  `BOTGE_SIDECAR_DOCS=1` (or `true`/`yes`) serves `/docs`, `/docs/oauth2-redirect`, and
  `/openapi.json` unauthenticated; they are off by default.
- `POST /v1/react`: accepts `reactant_a` (`0..32`), `reactant_b` (`0..32`), `condition`,
  `base_pool_size` (`2..=1024`), `overlay_pool_size` (`2..=128`), `exclude_base_indices`,
  `include_diagram`, and optional `quantum_huckel` (`circuit_label`, `trotter_steps` in `1..=4`,
  four finite `site_densities` in `[0, 1]` summing to `2.0 ± 1e-5`, and optional finite
  `homo_lumo_gap` in `(0, 20]`).
- Tagged `"outcome"` response:
  - `"reacted"`: includes `reaction_id`, `reaction_name`, `condition_used`, `product_smiles`,
    `product_formula`, `product_mw`, `product_ihd`, `delta_rings`, `delta_pi`, `inchi_key`,
    `base_index`, `overlay_index`, and optional `diagram_png_b64`.
  - `"no_reaction"`: explains the incompatibility and includes `hint_condition` / `hint_reaction`
    when another condition succeeds.
- `crates/botge-chemistry` enforces a 3-second deadline, at most 4 in-flight requests, and a 256 KiB
  response cap, with no retries and no fake-reaction fallback.

## Formal proofs & checks

- **Lean 4 + Mathlib (`chemistry/proofs/lean/`)**: zero-backdoor formalization mapping all 23 `.tex`
  labels across Part I and Part II to audited `BotgeChemLean` theorems (307 theorems, 167
  definitions across 10 modules: `Budget`, `Stoichiometry`, `Commutativity`, `Projection`,
  `QuantumChemistry`, `MolecularGraph`, `ReactionNetwork`, `HuckelTheory`, `ProjectionTheory`, and
  `Paper`). Part II proves the Generalized Nitrogen Rule, `IHD = β₁ + Π`, 7-element `ΔIHD`
  conservation, `(20, 8, 4)` connected components (diameter 5), bipartiteness of explicit regimes vs
  `base` self-loops on `(18, 19)`, rank-4 / nullity-3 stoichiometric conservation basis, exact
  rational Grover-5 atlas hit law (min `27/32`, mean `4010665/4194304`), Coulson–Rushbrooke pairing,
  open-polyene `P_N` and Frost–Musulin `C_N` spectra with Hückel `4n+2` vs `4n` rules, `16 × 16`
  Fock `[N, H(α, β)] = 0`, Gershgorin / Lie–Trotter commutator bounds, and exact `projectBase`
  pushforward `d_TV` and collision probabilities. Enforces strict Mathlib linters (including
  `unreachableTactic` and `unnecessarySeqFocus`), per-module `leanchecker`, memoized single-pass
  `audit_axioms --write-owned`, `owned.txt`/`export.ndjson` completeness checks, and 5-kernel
  `--paranoid` replay (`leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, `nanoda_bin`;
  pass `--skip-nanoda` to omit `nanoda_bin`).
- **Specification export (`chemistry/proofs/spec.json`)**: generated by `BotgeChemLean.ExportSpec`,
  embedded in `crates/botge-chemistry` via `include_str!` for Miri parity, and verified by
  `chemistry_tex.py`.
- **SymPy & Z3 (`chemistry/proofs/symbolic/`)**: symbolic stoichiometry, Z3 unbounded topology,
  rank/nullity, Grover-5 hit stats, Coulson–Rushbrooke, `16 × 16` Fock `[N, H] = 0`, Lie–Trotter
  norm, and pushforward `d_TV` / collision checks.
- **Exhaustive RDKit certificate**: verifies all 5,120 `(reactant_a, reactant_b, condition)` triples
  (`332` reactive: `166` explicit + `166` auto; `4,788` non-reactive: `3,930` explicit + `858`
  auto), including 7-element conservation (with H), the Nitrogen Rule, `IHD = β₁ + Π`, and exact
  `(ΔR, Δπ, ΔIHD)` deltas.
- **Full spec**: [Dark PDF](/Botge/papers/botge-chemistry.pdf) ·
  [Light PDF](/Botge/papers/botge-chemistry-light.pdf) ·
  [botge-chemistry.tex](https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex).

```sh
uv sync --locked --group dev --group proofs --extra chemistry
(cd chemistry/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs chemistry
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs chemistry --paranoid
```
