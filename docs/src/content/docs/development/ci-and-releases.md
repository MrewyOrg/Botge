---
title: CI & Releases
description: Branch flow, GitHub Actions workflows, candidate qualification, and Cloud Run deploys.
sidebar:
  order: 6
---

Changes reach `main` only via same-repository pull requests from `dev`. Merging to `main` does not
re-deploy; production deployment runs as an approval-gated step on the `main` PR.

The repository deletes head branches after merge, so merging the `dev` -> `main` PR would also
delete `dev`. `DevBranchRuleset` and the deletion-only `DevDeletionRuleset` both block that with no
bypass actors; keep `DevDeletionRuleset` bypass-free even if `DevBranchRuleset` ever regains one.
Merge with a short commitlint-clean commit message: the next release PR lints every commit since
`main`, and GitHub defaults the merge message to the PR body.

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

| Workflow                  | Trigger                   | Purpose                             |
| ------------------------- | ------------------------- | ----------------------------------- |
| `ci.yml`                  | `dev` PRs, Sunday cron    | Path-filtered domain CI + `CI` gate |
| `release.yml`             | PRs to `main`             | Calls `ci.yml`, qualifies & deploys |
| `docs.yml`                | `main` pushes, docs PRs   | Builds Starlight, TypeDoc, rustdoc  |
| `codeql.yml`              | `main` PRs/pushes, weekly | Actions, Go, Python, Rust, TS       |
| `dependency-security.yml` | PRs, weekly, dispatch     | Review + npm/Cargo/pip audits       |
| `ffmpeg-pin.yml`          | Weekly, dispatch          | Opens an issue on stale FFmpeg pin  |
| `warm-caches.yml`         | `main` manifests, weekly  | Pre-warms GitHub Actions caches     |
| `cleanup-caches.yml`      | PR closed                 | Prunes `refs/pull/<n>/merge` caches |
| `auto-assign.yml`         | Issues / PRs              | Auto-assigns issues and PRs         |

Reusable internal workflows (`_check-pr-target.yml`, `_ci-rust.yml`, `_ci-web-go.yml`,
`_ci-ios.yml`, `_ci-android.yml`, `_ci-science.yml`, `_ci-tooling.yml`, `_release-build.yml`,
`_release-deploy.yml`) and composite actions under `.github/actions/` are pinned in
`.github/workflows/actions.lock` via `gh actions-lock`.

## Release & Cloud Run deployment

- Ready `dev` -> `main` PRs build multi-platform OCI images (`mrewy/botge`, `mrewy/botge-quantum`,
  `mrewy/botge-chemistry`) with SPDX SBOMs, Docker Scout critical-vulnerability gates, and
  provenance attestations, plus the AMD64 `botge-activity-server` archive.
- After `production` approval, `_release-deploy.yml` deploys changed VM services over Google Cloud
  IAP via `botge-control` and deploys changed Activity images to Artifact Registry and Cloud Run.
- Commitlint validates PR titles and commit history against the target branch SHA.
