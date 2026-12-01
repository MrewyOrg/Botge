# Scripts

Repository tooling, CI gates, and developer checks live in the [`botge_dev`](botge_dev/) Python
package under `scripts/botge_dev/`, exposed via the `botge-dev` CLI.

## Setup

Sync the pinned root `.venv` with `uv`:

```sh
uv sync --locked --group dev --group proofs
```

Add `--extra quantum` or `--extra chemistry` when working on the Q# circuit or RDKit chemistry
sidecar. Run `.venv/bin/botge-dev doctor` to verify installed toolchains and
`.venv/bin/botge-dev --help` to list all subcommands.

## Package layout

- `scripts/botge_dev/cli.py`: root `cyclopts` CLI (`botge-dev`) wiring subcommand groups.
- `scripts/botge_dev/core/`: shared repository paths, Rich console helpers, subprocess runners, and
  JSON schema validators.
- `scripts/botge_dev/doctor.py`: environment diagnostics (`botge-dev doctor`).
- `scripts/botge_dev/web.py`: local dev web/Rust runner (`botge-dev web`).
- `scripts/botge_dev/quality/`: Python checks (`python` — Ruff `ALL`, strict Pyright, pytest with
  ≥90% per-file line and branch coverage), `pydoc`, `shell` (ShellCheck), `workflows`
  (`actionlint`), and `latex` (`chktex`/`lacheck`/`latexmk`).
- `scripts/botge_dev/ci/`: GitHub Actions helpers (`python-coverage`, `cargo-audit`, `matrix`,
  `summary`, `filters`).
- `scripts/botge_dev/rust/`: Rust static, coverage, Miri, dependency, and test FFmpeg installer
  (`botge-dev rust`).
- `scripts/botge_dev/ios/`: Xcode/SwiftFormat/SwiftLint/coverage checks, pinned tool builder, and
  Linux Swift doc tag verifier (`botge-dev ios`).
- `scripts/botge_dev/activity/`: Go Activity server staging and coverage checks
  (`botge-dev activity`).
- `scripts/botge_dev/proofs/`: Lean 4, SymPy/Z3, Rust certificate, and `.tex` verifiers for core,
  quantum, and chemistry (`botge-dev proofs`).
- `scripts/botge_dev/quantum/`: Q# lint, compilation, and circuit coverage (`botge-dev quantum`).
- `scripts/botge_dev/ops/`: GitHub and Compose backup helpers (`botge-dev ops`).
- `scripts/botge_dev/agent/`: reference snapshot caching and benchmark comparison
  (`botge-dev agent`).
- `scripts/assets/`: non-code assets such as the macOS LaunchAgent plist.

## Relocated standalone scripts

Non-Python leaves that run outside `.venv` live with the components they belong to:

- `.devcontainer/setup.sh`: devcontainer post-create bootstrap.
- `botge_control/client.sh`: remote deployment client piped over SSH to the production VM.
- `quantum/lint-qsharp.ts`: Q# linter runner invoked by `botge-dev quantum qsharp`.

## Rules

- Run `.venv/bin/botge-dev quality python` before finishing Python changes: every file under
  `scripts/botge_dev/`, `tests/python/`, `quantum/proofs/symbolic/`, and
  `chemistry/proofs/symbolic/` must pass Ruff `ALL`, strict Pyright, and ≥90% per-file line and
  branch coverage.
- Run `.venv/bin/botge-dev quality pydoc` when changing public module/function docstrings.
- Shell scripts checked by `botge-dev quality shell` use ShellCheck; `botge_control/` scripts are
  tested via Vitest in `tests/control/`.
