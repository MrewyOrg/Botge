---
title: Testing & Tooling (botge-dev)
description: Prerequisites, botge-dev CLI subcommands, test suites, and coverage gates.
sidebar:
  order: 7
---

Repository tooling, CI helpers, and cross-language verifiers live in `scripts/botge_dev/`, exposed
through `.venv/bin/botge-dev` (`.venv\Scripts\botge-dev.exe` on Windows).

## Platform support

| Area                        | macOS | Windows | Linux | Notes                          |
| --------------------------- | ----- | ------- | ----- | ------------------------------ |
| Activity, docs, Q#, MD      | Yes   | Yes     | Yes   | Node + `npm ci`                |
| Python (`botge-dev`, ML)    | Yes   | Yes     | Yes   | `uv` + `.venv`                 |
| Go Activity server          | Yes   | Yes     | Yes   | `go`, `gopls`, `golangci-lint` |
| Android app (`android/`)    | Yes   | Yes     | Yes   | JDK 21 + Android SDK           |
| Lean 4 proofs               | Yes   | Yes     | Yes   | `elan` + `lake`                |
| Windows Core (`Botge.Core`) | Yes   | Yes     | Yes   | Pure .NET SDK                  |
| Windows WinUI 3 (`Botge`)   | No    | Yes     | No    | Windows 11 + Windows App SDK   |
| iOS & macOS (`ios/`)        | Yes   | No      | No    | macOS + Xcode 27               |
| Rust bot (`crates/`)        | Yes   | Partial | Yes   | Unix `botge-control` / WSL2    |

## Setup

Exact versions still come from the repository's pins (`rust-toolchain.toml`, `.nvmrc`,
`.python-version`, `pyproject.toml`, `activity/server/go.mod`, `windows/global.json`, and the
`lean-toolchain` files under `proofs/`, `quantum/proofs/`, `chemistry/proofs/`, `analysis/proofs/`,
`analysis2/proofs/`, `analysis3/proofs/`, `theorem/proofs/`, `robotics/proofs/`, `orbital/proofs/`,
and `pqc/proofs/`).

### macOS

Run `brew bundle` from the repository root to install the system tools from `Brewfile`: `rustup`,
`pkgconf`, `opus`, `ffmpeg-full`, `fnm`, `go`, `gopls`, `golangci-lint`, `govulncheck`, `elan-init`,
`poppler`, `opa`, `regal`, `shellcheck`, `actionlint`, Temurin JDK 21, and Android command-line
tools. FFmpeg comes from `ffmpeg-full`, because the plain formula has no `libwebp`; run
`brew unlink ffmpeg` first if it is installed. Install Xcode 27+, `uv` (`required-version` in
`pyproject.toml`), and TeX separately, then finish with the shared toolchain steps below.

### Windows

Install the base toolchain with WinGet from the repository root (`winget.json`) in an
**Administrator** PowerShell so `Microsoft.DotNet.SDK.11` can install system-wide under
`C:\Program Files\dotnet\` (where C# Dev Kit looks by default):

```powershell
winget import -i winget.json --accept-package-agreements --accept-source-agreements
```

Enable **Windows Developer Mode** (Settings -> System -> For developers) for symlink creation and
MSIX sideloading, then restart your terminal and VS Code so `PATH` updates take effect. Install the
Go developer tools that WinGet does not package separately:

```powershell
go install golang.org/x/tools/gopls@latest
go install golang.org/x/vuln/cmd/govulncheck@latest
go install -ldflags "-X github.com/open-policy-agent/regal/pkg/version.Version=0.43.0" `
  github.com/open-policy-agent/regal@v0.43.0
```

Rust voice (`audiopus_sys`) links native dependencies and `crates/botge-control` targets Unix APIs,
so run full Rust workspace checks in WSL2 on Windows. Run PowerShell commands via
`.venv\Scripts\botge-dev.exe`; `.vscode/settings.json` lets `ms-python.python` discover `.venv` on
all platforms, disables `.env` injection into VS Code terminals, and configures Ruff to use the
environment's executable. If VS Code extension sync enables macOS/Android extensions on a machine
without their toolchains, disable `swiftlang.swift-vscode` (macOS-only) and either configure
`ANDROID_HOME` / `android/local.properties` or disable `JetBrains.kotlin-server` in this workspace.

### Linux (Debian / Ubuntu)

Install system build dependencies and developer tools with `apt`:

```sh
sudo apt update
sudo apt install -y build-essential pkg-config libopus-dev openjdk-21-jdk shellcheck curl unzip \
  poppler-utils
```

Install `rustup`, `fnm`, standalone `uv`, Go (exact patch in `activity/server/go.mod`), `elan`, and
the .NET SDK (`windows/global.json` — optional, for `Botge.Core` and `dotnet format`). Run
`.venv/bin/botge-dev rust install-ffmpeg` to fetch the pinned FFmpeg/FFprobe binaries with
`libwebp`, install `golangci-lint`, `opa`, `regal`, and `actionlint` (pinned versions checked by
`botge-dev doctor`), and install `gopls` and `govulncheck` with `go install`.

### Shared toolchains (all OSes)

- **Rust:** After installing `rustup`, let `rust-toolchain.toml` select the pinned nightly (plus the
  stable `rust-version` from `Cargo.toml` for production parity), and install `cargo-llvm-cov`,
  `cargo-hack`, and `cargo-udeps`.
- **Node:** Install the `.nvmrc` version (`fnm install`) and run `npm ci`.
- **uv:** Install the exact `required-version` from `pyproject.toml` (`[tool.uv]`) with uv's
  standalone installer (`uv self update <version>` moves an existing install).
- **Python:** Sync the pinned environment:

```sh
uv sync --locked --group dev --group proofs
```

Add `--extra quantum`, `--extra chemistry`, `--extra analysis`, `--extra robotics`, or
`--extra orbital` for the science sidecars. Run `.venv/bin/botge-dev doctor`
(`.venv\Scripts\botge-dev.exe doctor` on Windows) to check missing prerequisites; add `--go`,
`--proofs`, `--android`, or `--windows` for those areas (add `--latex` for TeX Live and Poppler PDF
checks).

### VS Code profiles

`.vscode/extensions.json` recommends only the shared core stack (`Botge: Core`) so opening the
monorepo does not install or launch Kotlin/Gradle, C#/.NET, CodeQL, or Regal language servers at
once. For other verticals, import the extension-only templates in `.vscode/profiles/` via
**Profiles: Import Profile...** (each includes shared base tooling and preserves personal
settings/keybindings):

| Profile           | File                                     | Verticals                        |
| ----------------- | ---------------------------------------- | -------------------------------- |
| `Botge: Core`     | `.vscode/profiles/core.code-profile`     | Rust, TS/Activity/Docs, Go, Py   |
| `Botge: Mobile`   | `.vscode/profiles/mobile.code-profile`   | iOS/macOS (`ios/`), Android      |
| `Botge: Proofs`   | `.vscode/profiles/proofs.code-profile`   | Lean 4, LaTeX, Q#, Python proofs |
| `Botge: Windows`  | `.vscode/profiles/windows.code-profile`  | C#/.NET and WinUI 3 (`windows/`) |
| `Botge: Security` | `.vscode/profiles/security.code-profile` | CodeQL, SARIF, OPA/Rego          |

### Docker Sandbox Kits

Five composable Docker Sandbox Kit v3 (`kind: mixin`) overlays under `docker/sandbox-kits/` mirror
the VS Code profiles above. Each kit installs its pinned Linux toolchains via a `lifecycle@1` hook,
writes a POSIX `/etc/profile.d/` script, and denies live Discord endpoints at runtime:

| Kit        | VS Code profile         | Toolchains installed                                |
| ---------- | ----------------------- | --------------------------------------------------- |
| `core`     | `core.code-profile`     | Rust (nightly + stable), Node, uv/Python, Go, Opus  |
| `mobile`   | `mobile.code-profile`   | JDK 21, Android command-line tools (`ios/` docs)    |
| `proofs`   | `proofs.code-profile`   | Lean 4 (`elan`), TeX Live, Poppler PDF tools        |
| `windows`  | `windows.code-profile`  | Pinned .NET SDK (`Botge.Core` Linux tests/format)   |
| `security` | `security.code-profile` | ShellCheck, Regal, `actionlint`, OPA, opt-in CodeQL |

Run a single vertical or stack multiple kits with the free local `sbx` CLI (avoid paid cloud
sandboxes such as `sbx flex` / `sbx+` per the cost policy):

```sh
sbx run sbx/antigravity:latest --kit ./docker/sandbox-kits/core
sbx run claude --kit ./docker/sandbox-kits/core
sbx run codex --kit ./docker/sandbox-kits/core --kit ./docker/sandbox-kits/proofs
```

Validate changes locally without pushing to a registry using Buildx and `kit-tck`:

```sh
docker buildx create --name kit-builder --driver docker-container --bootstrap
docker buildx build --builder kit-builder docker/sandbox-kits/core \
  -f docker/sandbox-kits/core/core.yaml \
  --platform linux/amd64 \
  -t ghcr.io/mrewyorg/botge-sandbox-core:7.6.1 \
  --output type=oci,dest=/tmp/botge-sandbox-core,tar=false
kit-tck validate --layout /tmp/botge-sandbox-core 7.6.1
```

iOS Xcode 27 builds (`ios/`) and WinUI 3 / MSIX builds (`windows/Botge.App`) still require native
macOS and Windows hosts; inside Linux sandboxes, `mobile` covers Android checks and
`ios swift-docs`, and `windows` covers pure .NET `Botge.Core` checks.

## Check reference

| Area        | Command                                 | What it checks                          |
| ----------- | --------------------------------------- | --------------------------------------- |
| Client WASM | `botge-dev client build-wasm`           | Build `botge-client-wasm` JS/WASM pkg   |
| Client FFI  | `botge-dev client build-uniffi`         | Generate Swift, Kotlin, C# bindings     |
| Parity      | `botge-dev client parity`               | Cross-client parity across toolchains   |
| Rust        | `.venv/bin/botge-dev rust static`       | rustfmt, Clippy, Rustdoc, doctests      |
| Rust        | `.venv/bin/botge-dev rust coverage`     | All tests + per-file coverage gate      |
| Rust        | `.venv/bin/botge-dev rust stable`       | All tests on stable `rust-version`      |
| Rust        | `.venv/bin/botge-dev rust miri`         | Pure Rust tests under Miri              |
| Rust        | `.venv/bin/botge-dev rust bench`        | Nightly libtest benchmarks              |
| Rust        | `.venv/bin/botge-dev rust dependencies` | `cargo-hack` + `cargo-udeps`            |
| TS / Docs   | `npm run check:static`                  | TypeScript, ESLint, Stylelint, Knip     |
| TS          | `npm run test:coverage`                 | Vitest + coverage gate                  |
| Activity    | `npm run check:markup -w activity`      | Vite build + `html-validate`            |
| Go origin   | `.venv/bin/botge-dev activity check`    | Lints, `govulncheck`, race tests, cov   |
| iOS         | `.venv/bin/botge-dev ios ci`            | XcodeGen, analyze, tests, 90% cov       |
| iOS         | `.venv/bin/botge-dev ios static`        | SwiftFormat, lint, doc tags             |
| iOS         | `.venv/bin/botge-dev ios lockdown`      | `Lockdown.xctestplan` with Lockdown     |
| Android     | `.venv/bin/botge-dev android ci`        | ktlint, detekt, Lint, 90% coverage      |
| Windows     | `.venv/bin/botge-dev windows ci`        | Format, analyzers, 90% cov, MSIX        |
| Python      | `.venv/bin/botge-dev quality python`    | Ruff `ALL`, strict Pyright, 90% cov     |
| Sidecars    | `botge-dev quality sidecar <name>`      | Ruff, Pyright, pytest, 90% branch cov   |
| Shell / CI  | `.venv/bin/botge-dev quality shell`     | ShellCheck                              |
| Workflows   | `.venv/bin/botge-dev quality workflows` | `actionlint` + inline shell             |
| CI filters  | `.venv/bin/botge-dev ci filters`        | `.github/ci-filters.yml` parity         |
| Markdown    | `npm run markdownlint`                  | Markdownlint across `.md` files         |
| Docs site   | `.venv/bin/botge-dev docs check`        | Markdownlint, Starlight, link check     |
| Q# & Proofs | `.venv/bin/botge-dev quantum qsharp`    | Q# lint, Base QIR, 100% coverage        |
| Proofs      | `.venv/bin/botge-dev proofs core`       | Lean 4 + stack/catalog/control traces   |
| Proofs      | `.venv/bin/botge-dev proofs quantum`    | Lean, spec, SymPy/Z3, Rust, TeX         |
| Proofs      | `.venv/bin/botge-dev proofs chemistry`  | Lean, spec, SymPy/Z3, RDKit, Rust, TeX  |
| Proofs      | `.venv/bin/botge-dev proofs analysis`   | Lean, spec, SymPy/Z3, mpmath, Rust, TeX |
| Proofs      | `.venv/bin/botge-dev proofs analysis2`  | Pure Lean 4, spec, TeX (Book Two)       |
| Proofs      | `.venv/bin/botge-dev proofs analysis3`  | Pure Lean 4, spec, TeX (Book Three)     |
| Proofs      | `.venv/bin/botge-dev proofs theorem`    | Pure Lean 4, spec, TeX (Botge Theorem)  |
| Proofs      | `.venv/bin/botge-dev proofs robotics`   | Lean, spec, SymPy/Z3, mpmath, Rust, TeX |
| Proofs      | `.venv/bin/botge-dev proofs orbital`    | Lean, spec, SymPy/Z3, mpmath, Rust, TeX |
| Proofs      | `.venv/bin/botge-dev proofs pqc`        | Lean, spec, SymPy/Z3, Rust, TeX         |
| LaTeX       | `.venv/bin/botge-dev quality latex`     | ChkTeX, LaCheck, dark/light builds      |
| Lectures    | `.venv/bin/botge-dev quality lectures`  | Beamer dark PPTX builds & OOXML audit   |
| Rego        | `regal lint . --format github`          | Rego policy lint                        |

All `botge-dev proofs` commands accept `--paranoid` to export the transitive owned Lean cone with
`leanexport` and replay it across five independent Lean `v4.36.0` checkers (`leanchecker-paranoid`,
`lean4lean`, `con-leche`, `con-ron`, and single-threaded `nanoda_bin`; add `--skip-nanoda` to omit
`nanoda_bin` during quick local loops). The nine Mathlib vertical runners also accept
`--skip-rust-lint` (used in CI, where `_ci-rust.yml` already runs workspace `fmt` and `clippy`).

For fast local loops, `proofs core` accepts `--only <stage>` (`lean`, `tickets`, `catalog`,
`control`, `guess`, `catalog-sync`), `rust static`, `rust coverage`, `rust stable`, and `rust miri`
accept `-p/--package <crate>` (repeatable), `quality latex` accepts `--only <vertical|stem|.tex>`
(repeatable) and `--skip-christmas`, `quality lectures` accepts `--only <vertical>` (repeatable,
e.g. `analysis3`, `analysis2`, `quantum`), `-l/--lecture`, `-v/--variant` (`dark` default, optional
`light`, `christmas`, `all`), `--out-dir`, and `--audit`, and `quality python` accepts
`--only <group>` (`tooling`, `analysis`, `quantum`, `chemistry`, `robotics`, `orbital`, `pqc`).

Rust tests build on both toolchains. Nightly-only pieces are scoped explicitly: `#[bench]`
benchmarks sit behind the `nightly-bench` feature of `botge` (which `rust static`, `rust coverage`
and `rust bench` enable), and Miri and the coverage gate run only on the pinned nightly.
`rust stable` builds and runs the same tests on the stable `rust-version` without coverage.

Run targeted tests (`cargo test --locked`, Vitest filters, `.venv/bin/botge-dev ios targeted`)
during iteration; CI enforces full coverage gates on PRs.
