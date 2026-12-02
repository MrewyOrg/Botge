---
title: Testing & Tooling (botge-dev)
description: Prerequisites, botge-dev CLI subcommands, test suites, and coverage gates.
sidebar:
  order: 5
---

Repository tooling, CI helpers, and cross-language verifiers live in `scripts/botge_dev/`, exposed
through `.venv/bin/botge-dev`.

## Setup

- **Rust:** Install via `rustup` (`rust-toolchain.toml` pins nightly; production builds also target
  the stable `rust-version` in `Cargo.toml`). Install `opus` + FFmpeg 9+ (`libwebp`, `ffprobe`), and
  pinned `cargo-llvm-cov`, `cargo-hack`, and `cargo-udeps`.
- **Node:** Use `.nvmrc` version and run `npm ci`.
- **Python:** Sync the pinned environment:

```sh
uv sync --locked --group dev --group proofs
```

Add `--extra quantum` or `--extra chemistry` for the Q# or RDKit sidecars. Run
`.venv/bin/botge-dev doctor` to check missing prerequisites.

## Check reference

| Area        | Command                                 | What it checks                       |
| ----------- | --------------------------------------- | ------------------------------------ |
| Rust        | `.venv/bin/botge-dev rust static`       | rustfmt, Clippy, Rustdoc, doctests   |
| Rust        | `.venv/bin/botge-dev rust coverage`     | All tests + per-file coverage gate   |
| Rust        | `.venv/bin/botge-dev rust miri`         | Pure Rust tests under Miri           |
| Rust        | `.venv/bin/botge-dev rust dependencies` | `cargo-hack` + `cargo-udeps`         |
| TS / Docs   | `npm run check:static`                  | TypeScript, ESLint, Stylelint, Knip  |
| TS          | `npm run test:coverage`                 | Vitest + coverage gate               |
| Activity    | `npm run check:markup -w activity`      | Vite build + `html-validate`         |
| Go origin   | `.venv/bin/botge-dev activity check`    | Lints, race tests, 90% Go coverage   |
| iOS         | `.venv/bin/botge-dev ios ci`            | SwiftFormat, SwiftLint, 90% coverage |
| Python      | `.venv/bin/botge-dev quality python`    | Ruff `ALL`, strict Pyright, 90% cov  |
| Shell / CI  | `.venv/bin/botge-dev quality shell`     | ShellCheck                           |
| Workflows   | `.venv/bin/botge-dev quality workflows` | `actionlint` + inline shell          |
| Markdown    | `npm run markdownlint`                  | Markdownlint across `.md` files      |
| Docs site   | `.venv/bin/botge-dev docs check`        | Markdownlint, Starlight, link check  |
| Q# & Proofs | `.venv/bin/botge-dev quantum qsharp`    | Q# lint, Base QIR, 100% coverage     |
| Proofs      | `.venv/bin/botge-dev proofs core`       | Lean 4 + Rust ticket/stack traces    |
| Proofs      | `.venv/bin/botge-dev proofs quantum`    | Lean 4, SymPy/Z3, cert, `.tex`       |
| Proofs      | `.venv/bin/botge-dev proofs chemistry`  | Lean 4, SymPy/Z3, 5,120 RDKit check  |
| LaTeX       | `.venv/bin/botge-dev quality latex`     | ChkTeX, LaCheck, dark/light builds   |
| Rego        | `regal lint . --format github`          | Rego policy lint                     |

Run targeted tests (`cargo test --locked`, Vitest filters, `.venv/bin/botge-dev ios targeted`)
during iteration; CI enforces full coverage gates on PRs.
