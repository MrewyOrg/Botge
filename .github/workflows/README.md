# GitHub workflows

Release through `dev` → same-repository PR to `main` → passing checks → approved production
deployment → merge. Merging does not deploy again.

## Architecture

### Entrypoints

- **[`ci.yml`](ci.yml) (`CI`).** Runs on PRs to `dev`, weekly on Sunday (full Rust Miri and
  feature/dependency checks), on demand, and via `workflow_call` from `release.yml`. Enforces
  [`_check-pr-target.yml`](_check-pr-target.yml), classifies changed paths against
  [`../ci-filters.yml`](../ci-filters.yml) (`dorny/paths-filter` with
  `predicate-quantifier: some-with-excludes`), dispatches applicable domain workflows and
  [`dependency-security.yml`](dependency-security.yml), and ends in a single `CI` gate job that
  writes a `$GITHUB_STEP_SUMMARY` status table via
  [`.venv/bin/botge-dev ci summary`](../../scripts/botge_dev/ci/render_summary.py).
- **[`release.yml`](release.yml) (`Release`).** Runs on PRs to `main`. Filters release candidate
  paths with `.venv/bin/botge-dev ci matrix`, calls `ci.yml`, qualifies native AMD64/ARM64 container
  candidates in [`_release-build.yml`](_release-build.yml) for ready same-repository `dev` PRs, and
  gates deployment behind the `production` environment in
  [`_release-deploy.yml`](_release-deploy.yml).
- **[`codeql.yml`](codeql.yml) (`CodeQL`).** Scans Actions, Go, Python, Rust, and TypeScript on PRs
  to `main`, pushes to `main`, weekly, and on demand. The Go row stages Activity assets and builds
  the origin for manual extraction; Rust caches its buildless extractor output.
- **[`dependency-security.yml`](dependency-security.yml) (`Dependency Security`).** Called by
  `ci.yml` on PRs and runs weekly/on demand. Reviews dependency changes and audits `npm`
  (workspace + integration), `cargo` (`cargo-audit` +
  [`.venv/bin/botge-dev ci cargo-audit`](../../scripts/botge_dev/ci/cargo_audit.py)), and `python`
  (`uv export` + `pip-audit`). Blocks **critical** vulnerabilities and scored Cargo advisories;
  unscored Cargo advisories are reported without blocking.
- **[`warm-caches.yml`](warm-caches.yml) (`Warm Caches`).** Populates `main` caches on manifest
  changes and refreshes them weekly before GitHub's seven-day eviction, sharing the exact same
  `.github/actions/*` setup actions used by CI.
- **[`cleanup-caches.yml`](cleanup-caches.yml) (`Clean closed PR caches`).** Deletes
  `refs/pull/<n>/merge` caches when a PR closes without checking out PR code.
- **[`auto-assign.yml`](auto-assign.yml).** Assigns issues and PRs without checking out PR code.

### Internal reusable workflows and composite actions

- **`_ci-rust.yml`.** `static` (including stable `rust-version` build) and `coverage` on all Rust
  PRs; `miri` and `dependencies` (`cargo-hack`/`cargo-udeps`) when `full` is true (`main` PRs and
  weekly schedule).
- **`_ci-web-go.yml`.** Prettier, Markdownlint, commitlint (skipped on draft PRs and Dependabot PR
  titles), TypeScript static/markup/coverage, and Go Activity server checks + image smoke test.
- **`_ci-ios.yml`.** `xcode-27` macOS runner for SwiftFormat, SwiftLint analyzer, simulator tests,
  and coverage.
- **`_ci-science.yml`.** `quantum-proofs`, `qsharp`, `chemistry-proofs`, `chemistry`, `core-proofs`,
  and `latex`.
- **`_ci-tooling.yml`.** Swift docs check (`botge-dev ios swift-docs`), Python checks
  (`botge-dev quality python`), ShellCheck (`botge-dev quality shell`), `botge-dev ci filters`,
  `botge-dev quality workflows`, `gh actions-lock --verify`, and `regal lint`.
- **Composite actions (`.github/actions/`).** `rust-setup`, `python-setup`, `lean-setup`,
  `ios-setup`, `actionlint-setup`, and `docker-build-setup`, referenced via `$/` and pinned in
  [`actions.lock`](actions.lock).

## Candidate and deployment

Ready PRs to `main` qualify changed container candidates on native AMD64 and ARM64 runners
(`_release-build.yml`):

- Rust bot (`mrewy/botge`), Quantum sidecar (`mrewy/botge-quantum`), and Chemistry sidecar
  (`mrewy/botge-chemistry`) build local OCI archives with provenance and SPDX SBOMs, scan SBOMs with
  Docker Scout, run container smoke tests, push per-architecture digests, assemble multi-platform
  indexes (`pr-<number>-<merge SHA>`), verify published SBOMs, and sign provenance attestations.
- Activity server (`botge-activity-server`) builds on AMD64, verifies its signed asset serving and
  SIGTERM shutdown via `TestActivityImage`, and uploads the tested OCI archive as a 7-day artifact.

After `production` approval, `_release-deploy.yml` re-verifies the open non-draft `dev` → `main` PR
and merge commit SHA, deploys changed VM services over Google Cloud IAP via
`botge_control/client.sh` and tags `:latest`, and uploads/attests/deploys any changed Activity
archive to Artifact Registry and Cloud Run. Unchanged images are retained without restarting.

See [recovery contracts](../../docs/PRODUCTION.md) and the
[cost policy](../../docs/PRODUCTION.md#cost-policy).

## GitHub settings

These settings live outside workflow files:

- `main` requires a PR, up-to-date checks, and a successful `production` deployment before merge.
- Required checks on `main`: `Validate / CI` and CodeQL's language analyses (`actions`, `go`,
  `python`, `rust`, `typescript`), plus the `production` deployment environment.
- `dev` enforces signed commits and non-fast-forward history without required status checks.
- The `production` environment requires approval and permits PR merge refs. Preserve its deployment
  secrets and reviewer settings.
- The organization Actions allowlist includes Scout; SHA pinning remains required via
  `actions.lock`. Default tokens are read-only and cannot approve PRs.

### Activity deployment on Cloud Run

Configure these Actions variables in the `production` environment:

- **`ACTIVITY_ARTIFACT_REGISTRY_IMAGE`:**
  `us-central1-docker.pkg.dev/xmrewy-project/xmrewy-containers/botge-activity-server`
- **`ACTIVITY_CLOUD_RUN_SERVICE`:** `botge-activity`
- **`ACTIVITY_GCLOUD_DEPLOY_SERVICE_ACCOUNT`:**
  `xmrewy-run-deploy@xmrewy-project.iam.gserviceaccount.com`
- **`ACTIVITY_CLOUD_RUN_RUNTIME_SERVICE_ACCOUNT`:**
  `xmrewy-run@xmrewy-project.iam.gserviceaccount.com`
- **`DISCORD_ACTIVITY_PUBLIC_KEY`:** The public key for the production Discord application

The approved job reuses `GCLOUD_WORKLOAD_IDENTITY_PROVIDER`. Its [Workload Identity
provider][google-federation] must allow the Botge repository in `production` to impersonate the
Activity deployer (Artifact Registry Writer on `xmrewy-containers`, Cloud Run Developer, Service
Account User on the runtime account). Grant `roles/run.invoker` to `allUsers` on first deploy so
Discord can reach it, and keep `/botge-api` pointed to the
[Rust bot's HTTPS endpoint](../../activity/README.md#api-https-endpoint).

[google-federation]:
  https://docs.cloud.google.com/iam/docs/workload-identity-federation-with-deployment-pipelines

## Local workflow checks

Optional local CodeQL runs use `.github/codeql/database/` and `.github/codeql/output/`.

```sh
# Python CodeQL
codeql database create .github/codeql/database/python \
  --language=python --build-mode=none --source-root=. \
  --codescanning-config=.github/codeql/codeql-config.yml
codeql database analyze .github/codeql/database/python \
  codeql/python-queries:codeql-suites/python-security-and-quality.qls \
  --format=sarif-latest --output=.github/codeql/output/python.sarif

# Go Activity origin CodeQL (after staging)
export GOTOOLCHAIN=local GOWORK=off
.venv/bin/botge-dev activity stage
db=$(mktemp -d .github/codeql/database/go-XXXXXXXX)
codeql database create "$db/db" --language=go --source-root=activity/server \
  --command='go build -a -mod=readonly ./...'
codeql database analyze "$db/db" \
  codeql/go-queries:codeql-suites/go-security-and-quality.qls \
  --format=sarifv2.1.0 --output=".github/codeql/output/${db##*/}.sarif"
```

### Workflow, filter, and shell lint

```sh
brew install shellcheck actionlint
.venv/bin/botge-dev quality shell
.venv/bin/botge-dev quality workflows
.venv/bin/botge-dev ci filters
```

When action versions or workflow membership change, regenerate the lockfile with
[gh-actions-lock](https://github.com/github/gh-actions-lock); do not edit it manually:

```sh
gh actions-lock
gh actions-lock --verify
gh actions-lock --verify-local
```
