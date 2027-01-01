# Botge guidance

Stack: Rust Discord bot, TypeScript/Go Activity, SwiftUI iOS/macOS app, Kotlin/Compose Android app,
WinUI Windows app. Find code via the [source map](#source-map), read
[architecture](docs/src/content/docs/development/index.md) for cross-crate changes, and keep
user/hosting guides in [docs/src/content/docs/](docs/src/content/docs/)
([live site](https://mrewyorg.github.io/Botge/)).

Formatters, linters, and compilers enforce style, docs, and safety across languages (rustfmt/Clippy,
Prettier/ESLint, SwiftFormat/SwiftLint, ktlint/detekt/Android Lint, `dotnet format` and the .NET
analyzers, Ruff/Pyright). Fix findings rather than silencing them; justified exceptions require a
reasoned `#[expect]`, commented `swiftlint:disable:next`, commented detekt/Lint setting, or
documented `.editorconfig`/`<NoWarn>` entry recorded in
[.agents/references/README.md](.agents/references/README.md). Subdirectory rules live in
[crates/AGENTS.md](crates/AGENTS.md), [ios/AGENTS.md](ios/AGENTS.md),
[android/AGENTS.md](android/AGENTS.md), [windows/AGENTS.md](windows/AGENTS.md),
[activity/server/AGENTS.md](activity/server/AGENTS.md), [quantum/AGENTS.md](quantum/AGENTS.md),
[quantum2/AGENTS.md](quantum2/AGENTS.md), [quantum3/AGENTS.md](quantum3/AGENTS.md),
[chemistry/AGENTS.md](chemistry/AGENTS.md), [analysis/AGENTS.md](analysis/AGENTS.md),
[analysis2/AGENTS.md](analysis2/AGENTS.md), [analysis3/AGENTS.md](analysis3/AGENTS.md),
[theorem/AGENTS.md](theorem/AGENTS.md), [robotics/AGENTS.md](robotics/AGENTS.md),
[orbital/AGENTS.md](orbital/AGENTS.md), and [pqc/AGENTS.md](pqc/AGENTS.md).

## Boundaries

- Preserve unrelated uncommitted work, credentials, local `.env`/`botge.config.json`, databases,
  `data/`, Docker volumes, and nginx cache; never expose secrets in logs, tests, or commits.
- Never hand-edit generated `target/`, `activity/dist/`, `coverage/`, or `node_modules/`.
- Live Discord tests require a separate test application and explicit authorization; check for an
  existing stack first and register commands only on that test app.
- Routine checks never deploy, set up, tear down, import, or prune; Docker cleanup is manual; keep
  [approval-gated deployment](docs/src/content/docs/development/ci-and-releases.md).
- Keep tooling/services free (standard public-repo GitHub runners; no paid infra, larger runners,
  storage, or trial credits); check
  [cost policy](docs/src/content/docs/hosting/production-contracts.md#cost-policy).
- Keep inline Mermaid diagrams in `docs/src/content/docs/` synced with implementation; do not add
  pre-rendered doc PNGs.

## TypeScript

- Add `as const` to every literal constant and literal data value (including inline loop arrays,
  e.g., `const PAGE_SIZE = 24 as const;`); skip mutated collections and give parameters with
  constant defaults their wider type.
- Prefer readonly types (`readonly` props/arrays, `ReadonlyMap`/`ReadonlySet`, `ts-essentials`
  `DeepReadonly` for nested snapshots); keep construction collections and DOM/SDK objects mutable as
  needed. Type assertions never replace validation.
- Keep the single `@packageDocumentation` comment in `activity/src/index.ts`.

## Validation

- [Testing & Tooling](docs/src/content/docs/development/testing-and-tooling.md) owns check commands,
  coverage gates, and prerequisites. Run targeted tests for changed code; run other whole
  suites/coverage gates only when asked (CI runs them), except Rust coverage below. Report failures
  and skipped checks.
- After writing or editing Rust code, always run `cargo fmt --check`,
  `cargo clippy --locked --workspace --all-targets -- -D warnings`, and
  `.venv/bin/botge-dev rust coverage` outside the sandbox (loopback test servers fail inside the
  sandbox) to verify formatting, Clippy, and the 90% per-file line, branch, function, and region
  gates. Re-run `fmt` and `clippy` after the final Rust edit, including coverage-test edits.
- Python helpers follow the [Python reference](.agents/references/python/README.md) and
  [Testing & Tooling](docs/src/content/docs/development/testing-and-tooling.md); run
  `.venv/bin/botge-dev doctor` after environment changes.
- In `**/proofs/symbolic/*.py`, use shared `require(...)` helpers rather than bare
  `if ...: raise SystemExit(...)` branches so the 90% per-file branch-coverage gate stays clean.
- When running Lean directly, `cd` into `<vertical>/proofs/lean` instead of passing `lake -d` from
  the repo root so `elan` picks up the directory's pinned `lean-toolchain`.
- Local CodeQL runs fall back to VS Code's extension CLI (`~/Library/Application`
  `Support/Code/User/globalStorage/github.vscode-codeql/distribution*/codeql/codeql` on macOS) when
  `codeql` is not on `PATH`; see
  [local workflow checks](docs/src/content/docs/development/ci-and-releases.md); remove contents
  inside `.github/codeql/{database,output}` without deleting tracked `.gitkeep` files.

## Pull requests and issues

- Branch flow: work on `<type>/<topic>` from `dev`, open a PR into `dev`, merge after the required
  `CI` check passes. `main` only takes same-repo PRs from `dev`; Dependabot targets `dev`. Nobody
  pushes to `dev` or `main` directly; rulesets have no bypass actors.
- Pre-PR readiness: before opening a PR (or answering whether a branch is ready to open a PR), run
  every check below after the final edit:
  - Rust: `cargo fmt --check`, `cargo clippy --locked --workspace --all-targets -- -D warnings`, and
    `.venv/bin/botge-dev rust coverage` (re-run after coverage-test edits).
  - Python tooling & symbolic proofs: `.venv/bin/botge-dev quality python` (covers `uv lock`, Ruff
    lint/format, strict Pyright, `tests/python/` including `leanchecker_modules`, and 90% per-file
    line and branch coverage across `scripts/` and `**/proofs/symbolic/*.py`).
  - Affected sidecars (every file, not single-file checks): `ruff check`, `ruff format --check`, and
    `pyright` across `<sidecar>/*.py <sidecar>/tests/*.py sidecars/*.py sidecars/tests/*.py`, plus
    sidecar pytest with 90% per-file line and branch coverage. Keep cross-sidecar helper names
    distinct to avoid CodeQL cross-file call-graph collisions.
  - Science proofs & LaTeX: `.venv/bin/botge-dev proofs <vertical>` for touched verticals and
    `.venv/bin/botge-dev quality latex --check-fresh` whenever `.tex` files change.
  - Docs & commits: `.venv/bin/botge-dev docs check` and `commitlint` against the current
    target-branch SHA.
- Commitlint: before opening/updating a PR, validate title
  (`printf '%s\n' "$PR_TITLE" | npx --no-install commitlint`) and commits
  (`npx --no-install commitlint --from="$BASE_SHA" --to=HEAD --verbose`) against the current
  target-branch SHA.
- PR labels: add area (`rust`, `swift`, `kotlin`, `csharp`, `go`, `docker`, `github_actions`,
  `documentation`; `lean` and `math` for science/proof work; plus `qsharp` for quantum) and kind
  (`enhancement`, `bug`); labels trigger no workflow.
- Issues: set issue type (`Task`, `Bug`, or `Feature`), labels, org fields `Priority`/`Effort` via
  `repos/MrewyOrg/Botge/issues/<number>/issue-field-values` (option names), and add to MrewyOrg
  project "Botge" (#2) with `Status` and `Phase`. Auto-assign sets assignees.

## Source map

- `crates/botge/src/main.rs`: configuration, lifecycle, health, and dependency wiring.
- `crates/botge-domain`: shared records, canonical IDs, validation, matching, and catalog rules.
- `crates/botge-storage`: redb schema and synchronous transactions; no adapter dependencies.
- `crates/botge-emotes`: providers, snapshots, 7TV events, and bounded rendering; no persistence.
- `crates/botge-app`: authorization, state coordination, batch mutations, and composition admission.
- `crates/botge-commands`: slash, component, modal, and prefix command adapters.
- `crates/botge-discord`: gateway and Discord access.
- `crates/botge-activity`: Axum routes, signed proxy input, and HTTP response mapping.
- `crates/botge-voice`: Songbird reconciliation through the application settings source.
- `crates/botge-quantum`: quantum emote register budget, pool planner, and Q# sidecar client.
- `crates/botge-chemistry`: 32-substrate organic atlas, compatibility bitmasks, pool planner, and
  RDKit sidecar client.
- `crates/botge-analysis`: `(lowercase name, id)` pool planner, closed-form worldline and `SU(3)`
  plaquette verifiers, certified flux-tube card, and analysis sidecar client.
- `crates/botge-robotics`: 5-DOF compose-arm planner, closed-form rollout verifier, and MuJoCo
  sidecar client for `/robot-emote`.
- `crates/botge-orbital`: chaotic planar three-body planner, closed-form invariant verifier, and
  LogH sidecar client for `/orbit-emote`.
- `crates/botge-test-support`: dev-only loopback, media, and log fixtures; keep features off
  production dependencies.
- `crates/botge-pqc`: hybrid `X25519`+`ML-KEM-768` and `Ed25519`+`ML-DSA-65` cryptography, chunked
  `ChaCha20Poly1305` backup envelopes, hash-chained audit logs, and release co-signing (no internal
  workspace dependencies).
- `crates/botge-control`: standalone `botge-control` binary for rootless Docker host provisioning,
  systemd socket-activated NDJSON control plane, atomic `state.json` rollback history, PQC backups,
  hash-chained audit logs, and co-signed self-update
  ([guide](docs/src/content/docs/hosting/botge-control.md)).
- `crates/botge-client-core`: pure safe client core for `/app/v1`, OAuth, discovery, live catalog
  sync, and multiplayer Guess.
- `crates/botge-client-wasm`: `wasm-bindgen` bindings for `activity/` and `extension/` (generated
  into gitignored `crates/botge-client-wasm/pkg/` via `botge-dev client build-wasm`).
- `crates/botge-client-uniffi` & `tools/uniffi-bindgen/`: `UniFFI` bindings for `ios/BotgeKit`,
  `android/ffi`, and `windows/Botge.Core` (generated via `botge-dev client build-uniffi`).
- `crates/botge-tui`: standalone `botge-tui` terminal client (`ratatui` + `crossterm`) for `/app/v1`
  and 7TV discovery, omitting Guess and `/emote-compose`
  ([user guide](docs/src/content/docs/user-guide/tui.md),
  [dev guide](docs/src/content/docs/development/tui.md)).
- Rust rules for all crates above: [crates/AGENTS.md](crates/AGENTS.md).
- `ios/`: SwiftUI iPhone and Mac app ([guide](ios/README.md), [rules](ios/AGENTS.md)); `BotgeKit`
  calls bearer-only `/app/v1` routes enabled by `BOTGE_APP_API=true`.
- `android/`: Kotlin/Compose app ([guide](android/README.md), [rules](android/AGENTS.md)); `core`
  calls the same bearer-only `/app/v1` routes as the iOS app.
- `windows/`: WinUI 3 Windows 11 app ([guide](windows/README.md), [rules](windows/AGENTS.md));
  `Botge.Core` calls the same bearer-only `/app/v1` routes.
- `activity/`: browser UI ([guide](activity/README.md)); root Vitest runs Activity and tooling
  tests. `activity/server/`: signed Go Activity origin ([rules](activity/server/AGENTS.md)).
- `extension/`: Chrome Manifest V3 extension ([guide](extension/README.md)) for `/app/v1` and 7TV
  emote pages; root Vitest runs Extension unit tests alongside Activity and tooling tests.
- `quantum/` & `quantum/proofs/`: Q# circuit, CPU-only FastAPI sidecar, Lean 4/SymPy+Z3 proofs, and
  `botge-dev proofs quantum` / `botge-dev quantum` verifiers ([guide](quantum/README.md),
  [rules](quantum/AGENTS.md), [spec](quantum/docs/botge-quantum.tex)).
- `quantum2/` & `quantum2/proofs/`: pure-abstraction Lean 4/Mathlib formalization and lecture-driven
  course on spectral, phase-space, and semiclassical quantum analysis on complex Hilbert space and
  `ℝⁿ` (no command, no sidecar, no Rust crate, no numerical certificates), run via
  `botge-dev proofs quantum2` (`--paranoid` optional) ([guide](quantum2/README.md),
  [rules](quantum2/AGENTS.md), [spec](quantum2/docs/botge-quantum2.tex)).
- `quantum3/` & `quantum3/proofs/`: pure-abstraction Lean 4/Mathlib formalization and lecture-driven
  course on scattering theory, many-body stability of matter, magnetic Schrödinger operators,
  semiclassical defect measures, NLS, Hartree mean-field limits, and quantum ergodicity importing
  `BotgeQuantum2Lean` via Lake local path dependency (no command, no sidecar, no Rust crate, no
  numerical certificates), run via `botge-dev proofs quantum3` (`--paranoid` optional)
  ([guide](quantum3/README.md), [rules](quantum3/AGENTS.md),
  [spec](quantum3/docs/botge-quantum3.tex)).
- `chemistry/` & `chemistry/proofs/`: CPU-only RDKit organic chemistry sidecar, Lean
  4/SymPy+Z3/RDKit proofs, and `botge-dev proofs chemistry` (`--paranoid` optional) verifiers
  ([guide](chemistry/README.md), [rules](chemistry/AGENTS.md),
  [spec](chemistry/docs/botge-chemistry.tex)).
- `analysis/` & `analysis/proofs/`: CPU-only 1D Euclidean harmonic path-integral and 2D SU(3)
  plaquette sidecar and zero-backdoor Lean 4/SymPy+Z3/mpmath proofs covering Part I (harmonic path
  integral), Part II (2D SU(3) Wilson lattice gauge theory), Part III (D-dim SU(3) strong-coupling
  area law, correlator clustering, and weak-coupling bridges), and Part IV (2D continuum SU(3) heat
  kernel, twisted moduli volumes, Weingarten/Makeenko-Migdal loop equations, algebraic HCIZ, A2
  Poisson instanton duality, and 9 signed certificates), run via `botge-dev proofs analysis`
  (`--paranoid` optional) ([guide](analysis/README.md), [rules](analysis/AGENTS.md),
  [spec](analysis/docs/botge-analysis.tex)).
- `analysis2/` & `analysis2/proofs/`: pure-abstraction Lean 4/Mathlib formalization of modern
  Hodge–Dirac theory, Hilbert complexes, de Rham and curved Kähler Hodge theory (including
  Hodge–Riemann bilinear relations), and Part V frontiers (Bochner flatness rigidity, Hodge heat
  semigroup/McKean–Singer, Witten deformation/twisted `U(1)` Hodge, and AKM bisectorial/periodic
  Kato square root) on `𝕋ⁿ` (no command, no sidecar, no Rust crate, no numerical certificates), run
  via `botge-dev proofs analysis2` (`--paranoid` optional) ([guide](analysis2/README.md),
  [rules](analysis2/AGENTS.md), [spec](analysis2/docs/botge-analysis2.tex)).
- `analysis3/` & `analysis3/proofs/`: pure-abstraction Lean 4/Mathlib formalization of modern
  harmonic analysis, Littlewood–Paley theory, Besov and Triebel–Lizorkin spaces, and Bony
  paradifferential calculus on `𝕋ⁿ` (no command, no sidecar, no Rust crate, no numerical
  certificates), run via `botge-dev proofs analysis3` (`--paranoid` optional)
  ([guide](analysis3/README.md), [rules](analysis3/AGENTS.md),
  [spec](analysis3/docs/botge-analysis3.tex)).
- `theorem/` & `theorem/proofs/`: pure-abstraction Lean 4 formalization of the Botge Theorem
  (multi-scale Porter–Duff `(base, overlay)` compositing, single-input normalization, and Bony
  paradifferential analysis on `𝕋ⁿ`) importing `BotgeAnalysis3Lean` via Lake local path dependency
  (no command, no sidecar, no Rust crate, no numerical certificates), run via
  `botge-dev proofs theorem` (`--paranoid` optional) ([guide](theorem/README.md),
  [rules](theorem/AGENTS.md), [spec](theorem/docs/botge-theorem.tex)).
- `robotics/` & `robotics/proofs/`: CPU-only MuJoCo emote-compose sidecar and zero-backdoor Lean
  4/SymPy+Z3/mpmath proofs for the 5-DOF compose arm, run via `botge-dev proofs robotics`
  (`--paranoid` optional) ([guide](robotics/README.md), [rules](robotics/AGENTS.md),
  [spec](robotics/docs/botge-robotics.tex)).
- `orbital/` & `orbital/proofs/`: CPU-only chaotic planar three-body LogH Yoshida-4 sidecar and
  zero-backdoor Lean 4/SymPy+Z3/mpmath proofs, run via `botge-dev proofs orbital` (`--paranoid`
  optional) ([guide](orbital/README.md), [rules](orbital/AGENTS.md),
  [spec](orbital/docs/botge-orbital.tex)).
- `sidecars/`: shared constant-time bearer auth (`sidecars/sidecar_auth.py`) across all five science
  sidecars.
- `pqc/` & `pqc/proofs/`: zero-backdoor Lean 4/SymPy+Z3 proofs and LaTeX spec for hybrid
  post-quantum cryptography backing `botge-control` (no slash command, no Python sidecar), run via
  `botge-dev proofs pqc` (`--paranoid` optional) ([guide](pqc/README.md), [rules](pqc/AGENTS.md),
  [spec](pqc/docs/botge-pqc.tex)).
- `proofs/lean/`: core Lean 4 formal proofs for tickets, stack control, catalog restore, and
  `botge-control` deploy/rollback/audit/update-policy state machines, run via
  `botge-dev proofs core` (`--paranoid` in CI).
- `scripts/botge_dev/`: Python CLI package (`botge-dev`) with `doctor`, `client`, `ci`, `quality`,
  `proofs`, `rust`, `ios`, `android`, `windows`, `activity`, `web`, `docs`, `quantum`, `ops`, and
  `agent` helpers ([guide](scripts/README.md)).
- `docker/hub/`: Docker Hub short descriptions and overviews, synced by `dockerhub-description.yml`
  ([guide](docker/hub/README.md)).
- `docker/sandbox-kits/`: composable Docker Sandbox Kit v3 mixins matching `.vscode/profiles/`
  (`core`, `mobile`, `proofs`, `windows`, `security`) ([guide](docker/sandbox-kits/README.md)).
- `Dockerfile` & `compose*.yaml` (`compose.yaml`, `build`, `activity`, `quantum`, `chemistry`,
  `analysis`, `robotics`, `orbital`): see
  [botge-control](docs/src/content/docs/hosting/botge-control.md) before changing deployment
  tooling.
