---
title: Organic Chemistry Emotes
description: 32-substrate RDKit reaction engine, SMARTS templates, and formal proofs.
sidebar:
  order: 3
---

The chemistry sidecar (`chemistry/`, `compose.chemistry.yaml`) powers `/react-emote` using a
CPU-only RDKit bimolecular reaction engine over a deterministic 32-substrate organic atlas.

## Reaction model

1. **Deterministic atlas mapping**: `crates/botge-chemistry` maps each catalog emote's immutable ID
   to one of 32 organic substrates, powering mutual reactant/condition autocomplete.
2. **Balanced SMARTS templates**: The sidecar evaluates eight heavy-atom-balanced SMARTS reaction
   templates across five conditions (`auto`, `heat`, `acid`, `base`, `palladium`).
3. **Pool projection**: Sanitized products are projected deterministically into the guild's sorted
   `(base, overlay)` emote pools while avoiding the input reactants.
4. **2D skeletal diagrams**: Compatible reactions optionally render a dark-mode 2D skeletal reaction
   PNG ($320 \times 120$, $\le 128\text{ KiB}$).

## HTTP contract

- `GET /healthz`: unauthenticated `{"status": "ok", "backend": "rdkit-cpu"}`.
- Every other route requires a constant-time `Authorization: Bearer <BOTGE_CHEMISTRY_SECRET>`,
  checked before the body is read, and the sidecar refuses to start without the secret.
  `BOTGE_SIDECAR_DOCS=1` (or `true`/`yes`) serves `/docs`, `/docs/oauth2-redirect`, and
  `/openapi.json` unauthenticated; they are off by default.
- `POST /v1/react`: accepts `reactant_a` (`0..32`), `reactant_b` (`0..32`), `condition`,
  `base_pool_size` (`2..=1024`), `overlay_pool_size` (`2..=128`), `exclude_base_indices`, and
  `include_diagram`.
- Tagged `"outcome"` response:
  - `"reacted"`: includes `reaction_id`, `reaction_name`, `condition_used`, `product_smiles`,
    `product_formula`, `product_mw`, `inchi_key`, `base_index`, `overlay_index`, and optional
    `diagram_png_b64`.
  - `"no_reaction"`: explains the incompatibility and includes `hint_condition` / `hint_reaction`
    when another condition succeeds.

## Formal proofs & checks

- **Lean 4 + Mathlib (`chemistry/proofs/lean/`)**: formal conservation and atlas properties.
- **SymPy & Z3 (`chemistry/proofs/symbolic/`)**: symbolic stoichiometry and condition checks.
- **Exhaustive RDKit certificate**: verifies all 5,120 `(reactant_a, reactant_b, condition)`
  triples.
- **Full spec**:
  [botge-chemistry.tex](https://github.com/MrewyOrg/Botge/blob/main/chemistry/docs/botge-chemistry.tex).

```sh
uv sync --locked --group dev --group proofs --extra chemistry
(cd chemistry/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs chemistry
```
