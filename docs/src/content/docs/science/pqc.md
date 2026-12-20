---
title: Post-Quantum Control-Plane Cryptography
description:
  Hybrid X25519 + ML-KEM-768 and Ed25519 + ML-DSA-65 cryptography backing botge-control, verified in
  Lean 4, SymPy/Z3, and LaTeX.
sidebar:
  order: 7
---

The `pqc/` vertical backs Botge's host control plane (`crates/botge-control`) with audited Rust
cryptography (`crates/botge-pqc`) and zero-backdoor formal proofs. Unlike the five science emote
verticals, **`pqc/` adds no Discord slash command and runs no Python sidecar or container**.

## Runtime design (`crates/botge-pqc`)

- **Hybrid key encapsulation**: Pairs classical `X25519` with FIPS 203 `ML-KEM-768` using a
  domain-separated `SHA3-256` combiner (`KEM_DOMAIN`) and compact 96-byte zeroized seeds.
- **Hybrid dual signatures**: Pairs `Ed25519` with FIPS 204 `ML-DSA-65` over framed transcripts
  (`SIG_DOMAIN`). Both component signatures must verify against an active (non-revoked) entry in a
  strict `PinnedTrustStore` (`#[serde(deny_unknown_fields)]`).
- **Encrypted backup envelopes**: Streams offline `botge.redb` backups into `64 KiB`
  `ChaCha20Poly1305` chunks (`botge.redb.pqc`) with canonical binary header framing, header-hash
  bound chunk AAD, a right-associated linear Merkle fold (`merkle_fold`), and a signed manifest
  (`backup.pqc.manifest.json`).
- **Hash-chained audit log**: Records `state.json` transitions in `state.chain.json` with monotonic
  `seq` numbers, `SHA3-256` link hashes (`entry_link_hash`), checked version and overflow guards,
  and hybrid signatures binding timestamps. `botge-control` prepares and signs the audit entry
  before mutating `state.json` on disk.
- **Release co-signing**: Co-signs `SHA256SUMS` as `SHA256SUMS.pqc.sig` using pinned release keys
  and rejects malformed signature layer digests even during legacy migration windows.

See [botge-control Setup](/Botge/hosting/botge-control/#post-quantum-security) for operator keys,
backup/restore commands, audit commands, and `self-update` rollout flags.

## Proof-to-runtime pipeline

```mermaid
flowchart LR
  tex["pqc/docs/botge-pqc.tex"] --> lean["BotgePqcLean (221 thm, 129 def)"]
  lean --> spec["ExportSpec -> pqc/proofs/spec.json"]
  spec --> rust["crates/botge-pqc (include_str!)"]
  spec --> sym["SymPy, finite-field NTT & Z3"]
  rust --> ctrl["crates/botge-control"]
  core["BotgeCoreLean.ControlState (12 thm)"] --> replay["RANDOM-CONTROL trace replay"]
  ctrl --> replay
```

## Formal proofs & checks

The specification ([Dark PDF](/Botge/papers/botge-pqc.pdf) ·
[Light PDF](/Botge/papers/botge-pqc-light.pdf) ·
[botge-pqc.tex](https://github.com/MrewyOrg/Botge/blob/main/pqc/docs/botge-pqc.tex)) and Lean
libraries cover both the underlying lattice/protocol math and the `botge-control` state machine:

- **Lean 4 + Mathlib (`pqc/proofs/lean/`, `BotgePqcLean`)**: 221 theorems and 129 definitions
  covering all 15 `.tex` labels (FIPS 203/204 arithmetic, NTT isomorphisms, compression rounding,
  hybrid combiners, Merkle AEAD envelopes, and fork-free audit chains). Checked per module by
  `leanchecker`, audited by `audit_axioms --write-owned` (`trustLevel = 0`, standard axioms only),
  and replayed across five external Lean `v4.36.0` kernels under `--paranoid`.
- **Core control-plane proofs (`proofs/lean/BotgeCoreLean/ControlState.lean`)**: 12 milestone
  theorems verifying duplicate-free bounded rollback history, service non-interference, explicit and
  implicit rollback semantics, prune protection, atomic audit-before-write invariants, and
  `self-update` policy soundness, paired with randomized Rust-to-Lean `RANDOM-CONTROL` trace replay
  in `crates/botge-control/src/conformance_tests.rs`.
- **Specification export (`pqc/proofs/spec.json`)**: Emitted by `BotgePqcLean.ExportSpec`, embedded
  in `crates/botge-pqc` via `include_str!` for Miri parity, and cross-checked against
  `botge-pqc.tex` by `scripts/botge_dev/proofs/pqc_tex.py`.
- **SymPy & Z3 (`pqc/proofs/symbolic/`)**: Independent polynomial, NTT, rounding, and SMT checks.
- **Rust verification**: `botge-dev proofs pqc` runs `cargo fmt --check`, `cargo clippy`, and
  `cargo test --locked -p botge-pqc --release`. On AArch64 hosts, `botge-dev rust miri` passes
  `--cfg keccak_backend="soft"` for `botge-pqc` so Miri stays on the portable Keccak backend.

```sh
uv sync --locked --group dev --group proofs
(cd pqc/proofs/lean && lake exe cache get)
.venv/bin/botge-dev proofs pqc
# Optional 5-kernel --paranoid replay:
.venv/bin/botge-dev proofs pqc --paranoid
```
