---
title: CI & Releases
description: Branch flow, GitHub Actions workflows, candidate qualification, and Cloud Run deploys.
sidebar:
  order: 8
---

Changes reach `main` only via same-repository pull requests from `dev`. Merging to `main` does not
re-deploy; production deployment runs as an approval-gated step on the `main` PR.

The repository deletes head branches after merge, so merging the `dev` -> `main` PR would also
delete `dev`. `DevBranchRuleset` and the deletion-only `DevDeletionRuleset` both block that with no
bypass actors; keep `DevDeletionRuleset` bypass-free even if `DevBranchRuleset` ever regains one.
Merge with a short commitlint-clean commit message: the next release PR lints every commit since
`main`, and GitHub merges PRs with their title and a blank body.

```mermaid
flowchart LR
  dev["dev branch"] --> pr["Same-repo PR to main"]
  pr --> ci["CI checks + CodeQL + Security"]
  ci --> build["Candidate build (AMD64 + ARM64 + Scout)"]
  build --> approve["Manual production approval"]
  approve --> deploy["botge-control VM + Cloud Run"]
  deploy --> merge["Merge to main"]
  merge --> pages["Docs GitHub Pages deploy"]
```

## Workflows

| Workflow                    | Trigger                    | Purpose                              |
| --------------------------- | -------------------------- | ------------------------------------ |
| `ci.yml`                    | PRs, `dev`, cron, dispatch | Filtered PR/push; full cron/dispatch |
| `ios.yml`                   | PRs, `dev`, cron, dispatch | Advisory iOS & macOS Xcode 27 checks |
| `release.yml`               | PRs to `main`              | Calls `ci.yml`, qualifies & deploys  |
| `docs.yml`                  | `main`, PRs, dispatch      | Builds Starlight, TypeDoc, rustdoc   |
| `codeql.yml`                | PRs, `main`, weekly        | Selective on `dev`; all 6 on `main`  |
| `dependency-security.yml`   | PRs, weekly, dispatch      | Review + npm/Cargo/uv/Gradle/NuGet   |
| `ffmpeg-pin.yml`            | Weekly, dispatch           | Opens an issue on stale FFmpeg pin   |
| `dockerhub-description.yml` | `main` pushes, PRs         | Syncs Docker Hub descriptions        |
| `warm-caches.yml`           | `dev`/`main` deps, weekly  | Saves the CI caches PRs restore      |
| `cleanup-caches.yml`        | PR closed                  | Prunes `refs/pull/<n>/merge` caches  |
| `auto-assign.yml`           | Issues / PRs               | Auto-assigns issues and PRs          |

A push to `dev` classifies the same path filters as a pull request, against the commit before the
push, and runs the domain jobs those paths would run on a `dev` pull request. Each push keeps its
own run, so a later push does not cancel the previous commit. Rust stays on that suite.
`check-pr-target` and dependency review stay pull-request only. Both the Sunday `schedule` and
manual `workflow_dispatch` runs execute all `ci.yml` stages unfiltered (Rust including Miri and
dependency checks, Web/Go, Android, Windows, Science/Proofs, and Tooling). `core-proofs` always runs
`--paranoid` multi-kernel Lean verification, while `main` PRs, weekly schedule runs, and manual
dispatches also enable `--paranoid` across `quantum-proofs`, `chemistry-proofs`, `analysis-proofs`,
`analysis2-proofs`, `analysis3-proofs`, `theorem-proofs`, `robotics-proofs`, `orbital-proofs`, and
`pqc-proofs`. `_ci-science.yml` runs those nine Mathlib suites as one matrix job (sharing the
`proofs-rust` `target/release` cache with `--skip-rust-lint`, since `_ci-rust.yml` already checks
`fmt` and `clippy` workspace-wide; pure-Lean `analysis2`, `analysis3`, and `theorem` skip Rust
setup) and all five sidecars as one matrix job calling `.venv/bin/botge-dev quality sidecar <name>`.
`ios.yml` runs the `xcode-27` preview jobs (`iOS lint, tests and coverage` including Lockdown Mode,
and `macOS build`) as a standalone advisory workflow (`continue-on-error: true`) outside `ci.yml` so
`xcode-27` runner shortages or failures never block `CI` or `Release`.

The C# job keeps `build-mode: manual`. `paths-ignore` does not apply to that traced build, so
restore and build set `UseArtifactsOutput` and an `ArtifactsPath` outside the source root. CodeQL
drops results from that directory. Non-Dependabot `dev` PRs run `codeql.yml` selectively for changed
languages (advisory inline alerts), while `main` PRs, pushes, the weekly schedule, and manual
dispatches run all six languages (`actions`, `go`, `python`, `rust`, `typescript`, `csharp`).

Reusable internal workflows (`_check-pr-target.yml`, `_ci-rust.yml`, `_ci-web-go.yml`,
`_ci-android.yml`, `_ci-windows.yml`, `_ci-science.yml`, `_ci-tooling.yml`, `_release-build.yml`,
`_release-deploy.yml`) and composite actions under `.github/actions/` are pinned in
`.github/workflows/actions.lock` via `gh actions-lock`.

### Actions caches

The repository has 10 GB of Actions cache, and GitHub evicts the least recently used caches beyond
that. Pull request runs only restore caches, so one copy serves every PR:

- `warm-caches.yml` saves the CI caches on `dev`, which PRs into `dev` restore. On `main` it keeps
  only the Miri and feature-combination Rust caches, which run just on release PRs and the weekly CI
  run. Its weekly run touches both sets so they are not evicted after seven idle days.
- The setup actions under `.github/actions/` save only on `dev`; `docs.yml` saves its rustdoc cache
  on `main` pushes, and the release build keeps its musl caches for the release PR.
- `cleanup-caches.yml` deletes what a PR stored when it closes.

### Docker Hub tags

Each Docker Hub repository gets three kinds of tag:

- `pr-<number>-<sha>`: the qualified candidate from a release PR. Editing the PR rebuilds it.
- `latest`: moved to the healthy digest after each production deploy.
- `X.Y.Z`: the `Cargo.toml` workspace version, added after the deploy only if the tag does not exist
  yet. A rebuilt image gets it on its new digest, and an image the release did not rebuild gets it
  on its current `latest`, so every release version exists in all six repositories. A release
  without a version bump keeps the earlier images under that version.

Docker Hub's tag mutability setting on each repository makes `^[0-9]+\.[0-9]+\.[0-9]+$` immutable,
so a version tag can never move or be deleted. `latest` and `pr-*` tags stay mutable.

### Docker Hub descriptions

`docker/hub/<repository>/` holds the short description (`description.txt`, at most 100 characters)
and overview (`overview.md`) of each Docker Hub repository. `dockerhub-description.yml` checks them
on pull requests and pushes them to Docker Hub when they change on `main`, so edit them in the
repository rather than on Docker Hub.

The sync job runs in the `docker-hub` environment, limited to `main`. Its
`DOCKERHUB_DESCRIPTION_TOKEN` secret is a Docker Hub personal access token for the `DOCKER_USERNAME`
account with the **Read, Write, Delete** scope, which Docker Hub requires to edit repository
descriptions. Keep it out of repository-level secrets so pull request workflows never see it.

## Release & Cloud Run deployment

- Ready `dev` -> `main` PRs build multi-platform OCI images (`mrewy/botge`, `mrewy/botge-quantum`,
  `mrewy/botge-chemistry`, `mrewy/botge-analysis`, `mrewy/botge-robotics`, `mrewy/botge-orbital`) in
  the `release-candidates` environment (`refs/pull/*/merge`) with SPDX SBOMs, Docker Scout
  critical-vulnerability gates, and provenance attestations, plus the AMD64 `botge-activity-server`
  archive and the Linux AMD64/ARM64 `botge-control` binaries when `crates/botge-control` or host
  templates change, plus cross-platform `botge-tui` binaries (Linux AMD64/ARM64 musl, macOS ARM64,
  Windows AMD64) when `crates/botge-tui` changes, plus the `botge-papers` bundle (36 compiled dark,
  light, and Christmas specification PDFs and 9 proof `spec.json` files) when LaTeX specs, styles,
  or proof specs change, plus the `botge-lectures` bundle (compiled dark `.pptx` decks placed beside
  their `.tex` sources under `*/lectures/`, currently 46 decks: 18 in `analysis3/lectures/`, 14 in
  `quantum2/lectures/`, and 14 in `quantum3/lectures/`) when lecture sources or
  `docs/latex/botge-slides.sty` change.
- After `production` approval, `_release-deploy.yml` deploys changed VM services over Google Cloud
  IAP via `botge-control`, deploys changed Activity images to Artifact Registry and Cloud Run,
  publishes the attested `botge-control` OCI artifact to `ghcr.io/mrewyorg/botge-control` (also
  co-signing `SHA256SUMS` as `SHA256SUMS.pqc.sig` when `BOTGE_CONTROL_PQC_SIGNING_KEY` is set in the
  `production` environment), publishes the attested `botge-tui` OCI artifact (all four platform
  binaries, `botge-tui-SHA256SUMS`, and `botge-tui.intoto.jsonl`) to `ghcr.io/mrewyorg/botge-tui`,
  publishes the attested `botge-papers` OCI artifact (all 36 PDFs, 9 proof `spec.json` files,
  `botge-papers-SHA256SUMS`, and `botge-papers.intoto.jsonl`) to `ghcr.io/mrewyorg/botge-papers`,
  and publishes the attested `botge-lectures` OCI artifact (46 dark `.pptx` decks across
  `analysis3`, `quantum2`, and `quantum3`, `botge-lectures-SHA256SUMS`, and
  `botge-lectures.intoto.jsonl`) to `ghcr.io/mrewyorg/botge-lectures`.
- Commitlint validates PR titles and commit history against the target branch SHA.
