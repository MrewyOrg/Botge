# Implementation references: compact index

These indexes record where Botge applies, adapts or skips the upstream guides its linters encode.
Agents need them only when a change touches one of the listed exceptions; the guides themselves are
cached for reference and do not need reading during routine work. Sources, retrieval dates, hashes
and licenses are recorded in the [manifest](sources.json).

## Rust

The [Rust baseline](rust/README.md) inventories the five pinned Rust references and their licenses.
Its [audit](rust/AUDIT.md) records the subguide review, fixes, and verification. The
[crate guidance](../../crates/AGENTS.md) owns Botge's checklist and deviations.

- **WebAssembly FFI exception (`crates/botge-client-wasm`)**: `crates/botge-client-wasm/Cargo.toml`
  relaxes the workspace `unsafe_code = 'forbid'` rule to `unsafe_code = 'deny'` at the crate root
  (`src/lib.rs`) solely so `#[wasm_bindgen]` proc-macro expansion can emit JS/WASM ABI glue. All
  hand-written crate logic lives in `crates/botge-client-wasm/src/bridge.rs` under
  `#![forbid(unsafe_code)]`.
- **UniFFI FFI exception (`crates/botge-client-uniffi`)**: `crates/botge-client-uniffi/Cargo.toml`
  relaxes the workspace `unsafe_code = 'forbid'` rule to `unsafe_code = 'deny'` at the crate root
  (`src/lib.rs`) solely so `uniffi::setup_scaffolding!()` and `uniffi` proc-macro expansions can
  emit C ABI scaffolding and `FfiConverter` glue. All hand-written crate logic lives in
  `crates/botge-client-uniffi/src/bridge.rs` under `#![forbid(unsafe_code)]`.

## Python

The [Python baseline](python/README.md) lists Botge's deviations from PEP 8/257, Google Python,
Python typing and modernization, Microsoft review guidance and selectively applicable Azure SDK
guidance; its [audit](python/AUDIT.md) maps each area to the check that enforces it. Source
snapshots and licenses use the same ignored cache and pinned manifest. Project exceptions and
remaining verification gaps are explicit in that baseline.

## Swift

The [Swift baseline](swift/README.md) lists Botge's deviations from the Swift API Design Guidelines,
the Google Swift Style Guide, the Swift 6 concurrency migration guide and the iOS sections of
Apple's Human Interface Guidelines; its [audit](swift/AUDIT.md) maps each area to its check. HIG
pages are DocC JSON with generated text extracts; they stay in the local cache and are never
committed. Lint and formatter exceptions are listed in that baseline.

## C# and Windows

The [C# baseline](csharp/README.md) lists Botge's deviations from the .NET coding conventions, the
Framework Design Guidelines, the runtime coding guidelines and the WinUI design pages; its
[audit](csharp/AUDIT.md) maps each area to its check. Analyzer and coverage exclusions are listed in
that baseline.

## Kotlin and Android

The [Kotlin baseline](kotlin/README.md) lists Botge's deviations from the Kotlin coding conventions,
the Compose API guidelines and Android's style, coroutines and architecture guidance; its
[audit](kotlin/AUDIT.md) maps each area to its check. detekt, Android Lint and Kover exceptions are
listed in that baseline.

## Go

The [Go baseline](go/README.md) inventories the official Go, Google and Uber references for the
Activity origin, including their subguides. Its [audit](go/AUDIT.md) records checks, review
questions, and local choices. Snapshots and licenses use the same ignored cache and pinned manifest.

## Q# and QDK

The [Q# baseline](qsharp/README.md) inventories the official Q# and QDK guides, language reference
subguides, compiler manifest/linter specs, and VS Code settings schema. Its [audit](qsharp/AUDIT.md)
records lint choices, code/config checks, and verification results.

## LaTeX

The [LaTeX baseline](latex/README.md) inventories the official LaTeX2e, `amsmath`, `mathtools`,
`hyperref`, `l2tabuen`, `nag`, `darkmode`, ChkTeX, and LaTeX Workshop references. Its
[audit](latex/AUDIT.md) records `.chktexrc` rules, VS Code configuration choices, and zero-warning
PDF build checks.

## Lean 4 and Mathlib

The [Lean baseline](lean/README.md) inventories the Mathlib contribution guides, the standard linter
set and syntax/environment linter specs, the Lake and `collectAxioms` references, and the VS Code
Lean 4 settings schema. Its [audit](lean/AUDIT.md) records the strict Lake options, the MIT header
license, the axiom audit, the spectral Bell full-spec formalization, `spec.json` export, and
verification commands (with Lean proofs now spanning core, quantum, chemistry, and analysis).
