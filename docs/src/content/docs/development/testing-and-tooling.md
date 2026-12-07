---
title: Testing & Tooling (botge-dev)
description: Prerequisites, botge-dev CLI subcommands, test suites, and coverage gates.
sidebar:
  order: 7
---

Repository tooling, CI helpers, and cross-language verifiers live in `scripts/botge_dev/`, exposed
through `.venv/bin/botge-dev`.

## Setup

On a Mac, `brew bundle` installs the system tools from the repository's `Brewfile`: rustup, FFmpeg
and Opus, fnm, Go and its tools, elan, OPA and Regal, ShellCheck, actionlint, JDK 21 and the Android
command-line tools. FFmpeg comes from `ffmpeg-full`, because the plain formula has no libwebp; run
`brew unlink ffmpeg` first if it is installed. Exact versions still come from the repository's pins,
as below, and Xcode, uv, the Cargo tools and TeX are installed separately.

- **Rust:** Install via `rustup` (`rust-toolchain.toml` pins nightly; production builds also target
  the stable `rust-version` in `Cargo.toml`). Install `opus` + FFmpeg 9+ (`libwebp`, `ffprobe`), and
  pinned `cargo-llvm-cov`, `cargo-hack`, and `cargo-udeps`.
- **Node:** Use `.nvmrc` version (`fnm install`) and run `npm ci`.
- **uv:** Install the exact `required-version` from `pyproject.toml` (`[tool.uv]`) with uv's
  standalone installer, which `uv self update <version>` can later move; Homebrew's uv only follows
  the latest release.
- **Python:** Sync the pinned environment:

```sh
uv sync --locked --group dev --group proofs
```

Add `--extra quantum` or `--extra chemistry` for the Q# or RDKit sidecars. Run
`.venv/bin/botge-dev doctor` to check missing prerequisites; add `--go`, `--proofs` or `--android`
for the Activity server, Lean proofs or Android app (JDK and SDK).

## Check reference

| Area        | Command                                 | What it checks                       |
| ----------- | --------------------------------------- | ------------------------------------ |
| Rust        | `.venv/bin/botge-dev rust static`       | rustfmt, Clippy, Rustdoc, doctests   |
| Rust        | `.venv/bin/botge-dev rust coverage`     | All tests + per-file coverage gate   |
| Rust        | `.venv/bin/botge-dev rust stable`       | All tests on stable `rust-version`   |
| Rust        | `.venv/bin/botge-dev rust miri`         | Pure Rust tests under Miri           |
| Rust        | `.venv/bin/botge-dev rust bench`        | Nightly libtest benchmarks           |
| Rust        | `.venv/bin/botge-dev rust dependencies` | `cargo-hack` + `cargo-udeps`         |
| TS / Docs   | `npm run check:static`                  | TypeScript, ESLint, Stylelint, Knip  |
| TS          | `npm run test:coverage`                 | Vitest + coverage gate               |
| Activity    | `npm run check:markup -w activity`      | Vite build + `html-validate`         |
| Go origin   | `.venv/bin/botge-dev activity check`    | Lints, race tests, 90% Go coverage   |
| iOS         | `.venv/bin/botge-dev ios ci`            | SwiftFormat, SwiftLint, 90% coverage |
| Android     | `.venv/bin/botge-dev android ci`        | ktlint, detekt, Lint, 90% coverage   |
| Windows     | `.venv/bin/botge-dev windows ci`        | Format, analyzers, 90% coverage      |
| Python      | `.venv/bin/botge-dev quality python`    | Ruff `ALL`, strict Pyright, 90% cov  |
| Shell / CI  | `.venv/bin/botge-dev quality shell`     | ShellCheck                           |
| Workflows   | `.venv/bin/botge-dev quality workflows` | `actionlint` + inline shell          |
| Markdown    | `npm run markdownlint`                  | Markdownlint across `.md` files      |
| Docs site   | `.venv/bin/botge-dev docs check`        | Markdownlint, Starlight, link check  |
| Q# & Proofs | `.venv/bin/botge-dev quantum qsharp`    | Q# lint, Base QIR, 100% coverage     |
| Proofs      | `.venv/bin/botge-dev proofs core`       | Lean 4 + random stack/catalog traces |
| Proofs      | `.venv/bin/botge-dev proofs quantum`    | Lean 4, SymPy/Z3, cert, `.tex`       |
| Proofs      | `.venv/bin/botge-dev proofs chemistry`  | Lean 4, SymPy/Z3, 5,120 RDKit check  |
| LaTeX       | `.venv/bin/botge-dev quality latex`     | ChkTeX, LaCheck, dark/light builds   |
| Rego        | `regal lint . --format github`          | Rego policy lint                     |

Rust tests build on both toolchains. Nightly-only pieces are scoped explicitly: `#[bench]`
benchmarks sit behind the `nightly-bench` feature of `botge` (which `rust static`, `rust coverage`
and `rust bench` enable), and Miri and the coverage gate run only on the pinned nightly.
`rust stable` builds and runs the same tests on the stable `rust-version` without coverage.

Run targeted tests (`cargo test --locked`, Vitest filters, `.venv/bin/botge-dev ios targeted`)
during iteration; CI enforces full coverage gates on PRs.
