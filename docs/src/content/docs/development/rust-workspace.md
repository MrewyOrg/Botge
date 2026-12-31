---
title: Rust Workspace
description: Private Rust crate responsibilities, dependency rules, and Serenity notes.
sidebar:
  order: 2
---

The root `Cargo.toml` is a virtual workspace whose default member is `botge`. Run
`cargo check --workspace` (or `botge-dev rust static`) to check all crates.

## Crate map

| Crate                 | Responsibility                                                  |
| --------------------- | --------------------------------------------------------------- |
| `botge`               | Configuration, startup wiring, health listener, CLI flags       |
| `botge-domain`        | Shared records, canonical IDs, validation, catalog matching     |
| `botge-storage`       | Synchronous `redb` schema, transactions, quotes, stacks         |
| `botge-emotes`        | 7TV snapshots, WebSocket events, bounded FFmpeg rendering       |
| `botge-app`           | Authorization, state coordination, Guess rooms, admission       |
| `botge-commands`      | Slash, component, modal, and prefix command adapters            |
| `botge-discord`       | Gateway, Discord OAuth, `GuildAccess` implementation            |
| `botge-activity`      | Axum routes, Ed25519 proxy verification, `/app/v1` routes       |
| `botge-voice`         | Songbird voice reconciliation via `VoiceSettingsSource`         |
| `botge-quantum`       | Register budget, pool planner, 30 s Q# sidecar client           |
| `botge-chemistry`     | 32-substrate atlas, pool planner, RDKit sidecar client          |
| `botge-analysis`      | Harmonic path-integral pool planner, worldline verifier, client |
| `botge-robotics`      | 5-DOF compose-arm planner, rollout verifier, MuJoCo client      |
| `botge-orbital`       | Chaotic planar three-body planner, invariant verifier, client   |
| `botge-pqc`           | Hybrid `X25519`+`ML-KEM-768`, `Ed25519`+`ML-DSA-65`, audit log  |
| `botge-control`       | Standalone rootless Docker host control plane (`botge-control`) |
| `botge-client-core`   | Pure safe `/app/v1`, OAuth, discovery, sync, and Guess core     |
| `botge-client-wasm`   | `wasm-bindgen` bindings for `activity/` and `extension/`        |
| `botge-client-uniffi` | `UniFFI` bindings for `ios/BotgeKit`, `android/`, `windows/`    |
| `botge-tui`           | Standalone `ratatui` terminal client for `/app/v1` and 7TV      |
| `botge-test-support`  | Dev-only loopback, media, and log fixtures                      |

`crates/botge/tests/architecture.rs` enforces allowed production edges and keeps `test-util`
features out of production dependencies.

## Tests, allocators, and Serenity

- Native test and benchmark binaries use `mimalloc`; Miri uses the system allocator.
- `crates/botge/tests/rust_cli.rs` verifies the compiled CLI without Discord credentials.
- Reviewed against Serenity `0.12.5`: voice status uses `Http::edit_voice_status` directly to avoid
  extra channel `PATCH` calls, and OAuth code exchange uses a bounded shared `reqwest` client with
  disabled redirects.
