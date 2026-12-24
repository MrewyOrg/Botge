# Post-Quantum Cryptography Proofs (`pqc/`)

Formal proofs, symbolic/SMT cross-checks, and the mathematical specification backing Botge's hybrid
post-quantum security layer. Unlike the science sidecar verticals, there is **no Python sidecar or
container**: runtime cryptography lives in Rust (`crates/botge-pqc` and `crates/botge-control`).

## Layout

- `pqc/docs/botge-pqc.tex` / `botge-pqc.pdf`: Mathematical specification (source of truth).
- `pqc/proofs/lean/` (`BotgePqcLean`): Zero-backdoor Lean 4 + Mathlib (`v4.36.0`) proofs covering
  FIPS 203 (ML-KEM-768) and FIPS 204 (ML-DSA-65) arithmetic, NTT isomorphisms, compression rounding,
  hybrid combiners, Merkle AEAD envelopes, and hash-chained audit logs.
- `pqc/proofs/spec.json`: Exported specification emitted directly by `BotgePqcLean.ExportSpec`.
- `pqc/proofs/symbolic/`: Independent SymPy, finite-field NTT, and Z3 SMT checks.

## Verification

```sh
.venv/bin/botge-dev proofs pqc
.venv/bin/botge-dev proofs pqc --paranoid
.venv/bin/botge-dev quality latex
```
