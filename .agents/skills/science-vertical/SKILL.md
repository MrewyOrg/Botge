---
name: science-vertical
description: >-
  Use when adding, reconciling, or auditing a Botge science sidecar vertical (such as quantum,
  chemistry, analysis, or a new mathematical domain) across crates, Python sidecars, Lean proofs,
  botge-control, CI/release workflows, CodeQL, and Starlight documentation.
---

# Botge Science Vertical Checklist

Follow this workflow whenever adding a new science sidecar vertical or auditing separation across
existing science verticals (`quantum`, `chemistry`, `analysis`).

## 1. Isolation & End-to-End Wiring

1. **Crate boundary & sibling tests**: Create `crates/botge-<name>` depending only on `botge-domain`
   (enforced by `crates/botge/tests/architecture.rs`). Place unit tests in sibling `tests.rs` files
   (`#[cfg(test)] mod tests;`) so production files stay cleanly at `>= 95%` coverage across
   branches, lines, functions, and regions. Wire commands in `crates/botge-commands` and
   state/metrics in `crates/botge-app` and `crates/botge` without cross-vertical imports.
2. **Sidecar & Compose**: Add `<name>/` (`Dockerfile`, `Dockerfile.rego`, `server.py`, `tests/`) and
   `compose.<name>.yaml` wired into `crates/botge-control` stack/deploy flows.
3. **Pyright & pytest isolation (`pyproject.toml`)**: Never add sidecar directories (like
   `analysis`) to root `[tool.pyright] include` or `extraPaths`, or sidecar tests (`analysis/tests`)
   to `[tool.pytest.ini_options] testpaths`. Only `<name>/proofs/symbolic` belongs in root config;
   adding a sidecar dir shadows `quantum/server.py` and `chemistry/server.py` and breaks
   `Tooling and lint` when sidecar extras are absent. Sidecar CI runs `PYTHONPATH=<name>` in
   `.github/workflows/_ci-science.yml`.
4. **CI, release & Docker Hub**:
   - Update `.github/ci-filters.yml`, `.github/workflows/ci.yml`, `.github/workflows/release.yml`,
     and `docker/hub/` descriptions synced by `dockerhub-description.yml`.
   - In `.github/workflows/_release-build.yml`, pass `--env BOTGE_<NAME>_SECRET=release-smoke` and
     `-H "Authorization: Bearer release-smoke"` to the container smoke test so
     `sidecars/sidecar_auth.py` fail-closed auth succeeds.
5. **Decoupled documentation**: Add `docs/src/content/docs/science/<name>.md` and update
   `docs/src/content/docs/user-guide/science-emotes.md` without mixing verticals. Run
   `.venv/bin/botge-dev docs check` (`markdownlint` MD013 enforces a 100-column max line width).

## 2. Zero-Backdoor Proofs & Symbolic Speed

1. **Lean 4**: Disallow `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`,
   `set_option`, and `#print axioms`. Enforce `trustLevel = 0` axiom audit (`propext`,
   `Classical.choice`, `Quot.sound`), per-module `leanchecker`, and `ExportSpec` == `spec.json`.
2. **SymPy symbolic checks**: Never call `sp.expand(...)` on unsimplified rational outputs from
   `Matrix.LUsolve(...)`; simplify/cancel or substitute numerical/rational points first to avoid
   exponential expression blowup.
3. **Miri parity**: Embed `<name>/proofs/spec.json` via `include_str!` in Rust domain tests rather
   than performing runtime file I/O under `cargo miri test`.

## 3. Sidecar Auth & 100% Python Branch Coverage

1. Authenticate all non-`/healthz` sidecar routes with `sidecars/sidecar_auth.py` and refuse startup
   if the secret env var is unset or blank.
2. Keep server entrypoints and `scripts/botge_dev/proofs/<name>.py` free of dead branches (such as
   unreachable `sys.path` loops) and test every CLI/export branch so
   `.venv/bin/botge-dev ci python-coverage` and `.venv/bin/botge-dev quality python` pass.

## 4. Local CodeQL, Milestone Cadence & Pre-PR Readiness

1. When cleaning local CodeQL databases, remove only contents inside
   `.github/codeql/{database,output}` while preserving tracked `.gitkeep` files.
2. Review, fix, and commit cleanly after each milestone.
3. **Before opening a PR (or answering if ready to open a PR)**, run all CI-equivalent checks
   locally rather than partial suites:
   - `.venv/bin/botge-dev rust coverage` (enforces 95% per-file lines/branches/functions/regions)
   - `.venv/bin/botge-dev rust static`
   - `.venv/bin/botge-dev quality python`
   - Sidecar Ruff, `PYTHONPATH=<name> .venv/bin/python -m pyright`, and coverage check
   - `.venv/bin/botge-dev docs check`, `.venv/bin/botge-dev proofs <name>`, and `commitlint`
