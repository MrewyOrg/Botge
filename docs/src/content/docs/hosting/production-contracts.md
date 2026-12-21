---
title: Production Contracts & Cost Policy
description: Readiness probes, metrics, digest rollbacks, backups, security gates, and cost rules.
sidebar:
  order: 4
---

## Deployment and readiness

### Rust bot on the VM

Install and update `/usr/local/bin/botge-control` before the first digest deployment. Image
deployments do not update host binaries or instance configs.

The `botge-control` socket handler receives the approved digest, verifies Compose uses `BOTGE_IMAGE`
(or `BOTGE_QUANTUM_IMAGE` / `BOTGE_CHEMISTRY_IMAGE` / `BOTGE_ANALYSIS_IMAGE` /
`BOTGE_ROBOTICS_IMAGE` / `BOTGE_ORBITAL_IMAGE`), waits for readiness, and checks the running image
reference and health. It atomically saves the reference and up to five prior verified digests in
`state.json`; `up` and digest-free `deploy` reuse the pinned digest. If the candidate fails to start
or become healthy, the handler automatically restores the previously saved digest with the same
image and health checks, streams the result, and returns `error`. If that restore fails too, the
handler stops the service. Previous images remain available for `botge-control rollback`, which
steps one image back through the history each time. There is no unpinned deploy.

The private listener defaults to `127.0.0.1:3081` and starts without Activity credentials:

| Endpoint   | Meaning                                                                          |
| ---------- | -------------------------------------------------------------------------------- |
| `/healthz` | The process responds; stays successful during Discord reconnects.                |
| `/readyz`  | HTTP 204 after Discord Ready/Resumed; 503 before readiness or during reconnects. |
| `/metrics` | Prometheus text counters since the process started.                              |

`/metrics` reports Discord commands by name, compositions by outcome (`image`, `rejected`, `busy`,
`error`), quantum emote sidecar sample outcomes (`botge_quantum_samples_total{outcome}`), chemistry
sidecar reaction outcomes (`botge_chemistry_reactions_total{outcome}`), analysis sidecar path
evaluations (`botge_analysis_requests_total{outcome}`), robotics rollouts
(`botge_robotics_rollouts_total{outcome}`), orbital rollouts
(`botge_orbital_rollouts_total{outcome}`), gauge mosaic samples
(`botge_gauge_mosaics_total{outcome}`), a render-time histogram for successful compositions,
Activity API responses by route and status, 7TV event stream reconnects, gateway readiness, and the
running version. Labels come from fixed sets, so the series count stays bounded. Counters reset on
restart. Read it from the host with:

```bash
docker compose exec botge wget -qO- http://127.0.0.1:3081/metrics
```

Compose runs `--healthcheck` against `/readyz` every ten seconds, with a two-second request timeout,
a 30-second startup grace period, and six consecutive failures before marking the container
unhealthy. Unhealthy status alone does not restart it.

### Go Activity origin on Cloud Run

The release workflow qualifies the Go image before production approval and publishes the tested
digest to Artifact Registry after approval. Cloud Run probes `/healthz` to start the revision. An
administrator enables public invocation on the service so Discord's signed content requests can
reach it.

Use the Cloud Run hostname for the Discord `/` mapping and the VM's API HTTPS endpoint for
`/botge-api`. Verify a cold launch, assets, catalog history, and voice settings through Discord. On
a broken launch or sustained origin errors, [send traffic back to the last known-good
revision][run-rollback].

## Backups and recovery

Operator targets: an encrypted off-host backup daily, 30 days of retention, an owner for failures,
and a restore exercise at least quarterly and after storage or schema changes. Keep the image digest
and configuration with recovery records; store credentials separately.

Run `sudo botge-control --instance <name> backup NEW_DIRECTORY` on the host (or
`.venv/bin/botge-dev ops backup-compose NEW_DIRECTORY` in a local dev checkout). The parent
directory must exist; the destination must not. Backup, restore, and import require the container
database directory to resolve to `/app/data`. The command shares the deployment lock, stops Botge,
copies `redb`, verifies all tables read-only with the running image, and writes `SHA256SUMS` and
`image-id`. Even on failure, it restarts the original container. Upload successful backups to
encrypted off-host storage.

The database records its schema version in a `meta` table. Startup and `--verify-database` reject a
version the image does not support and leave the file unchanged, so restore a backup only with an
image that reads its version. Catalog history, personal quotes, and saved emote stack tables are
additive.

To restore:

1. Run `sudo botge-control --instance <name> restore <backup-dir> --start`, which verifies
   `SHA256SUMS`, acquires the maintenance lock, runs `--verify-database` on the staged copy while
   Botge keeps running, stops Botge, moves the current database to `botge.redb.pre-restore`,
   installs `botge.redb` into `/app/data` with `0600` UID/GID `1000` ownership, verifies it again,
   and starts Botge. A backup that fails verification changes nothing. If installing or the second
   check fails, the previous database is put back (and started again with `--start`), so a retry
   starts from it.
2. Never remove the volume to restore data. Use a separate test application to check guild settings,
   added emotes, rendering, voice selection, and synthetic quotes.

For image rollback, run `botge-control rollback botge` (or
`botge-control deploy botge sha256:PREVIOUS_DIGEST`). Rolling back an image does not undo database
writes or migrations.

## Dependency security

Dependency review, npm/Cargo/pip/Gradle/NuGet audits, and Docker Scout block critical
vulnerabilities. Scout checks both AMD64 and ARM64 platforms across all six Docker Hub images
(`botge`, `botge-quantum`, `botge-chemistry`, `botge-analysis`, `botge-robotics`, `botge-orbital`),
including unfixed findings. Cargo maintenance warnings and advisories without severity scores are
informational. Full audits run weekly and on demand. Exceptions need an advisory ID, affected path,
reachability evidence, owner, expiry, and follow-up fix.

## Monitoring and repository controls

Monitor readiness, restarts, disk space, backup age, and deployment/audit failures. Assign an owner,
configure a notification destination, and test delivery. The `main` ruleset requires `Validate / CI`
(including dependency review and npm/Cargo/pip/Gradle/NuGet audits), `Analyze (actions)`,
`Analyze (go)`, `Analyze (python)`, `Analyze (rust)`, `Analyze (typescript)`, `Analyze (csharp)`,
CodeQL code scanning, and the approved `production` deployment.

## Cost policy

All project tooling and services must remain free to use without trial credits or paid overages:

- Use Compose on existing hardware or a verified free-tier host. Docker Desktop's free license must
  cover the use; Docker Engine is an alternative.
- Keep the repository public and use standard GitHub-hosted runners. Avoid larger runners and paid
  build services. Stay within included cache/artifact storage and verify account spending controls.
  The iOS and macOS jobs use the standard `xcode-27` runner (the preview image with Xcode 27), which
  is free for public repositories; never switch it to its paid larger variant.
- Build the iPhone and Mac app with a free Apple ID: Xcode signs it for your own devices, and each
  install expires after seven days. Do not depend on the paid Apple Developer Program.
- Keep Docker Hub and the enabled Scout repository within their free entitlements. Retain rollback
  images without enabling paid registry features.
- Keep Activity candidates in Artifact Registry within the billing account's shared 0.5 GiB-month
  storage allowance and verify transfer costs. Configure cleanup for superseded candidate tags and
  preserve digests used by deployments and rollback.
  [Artifact Registry pricing](https://cloud.google.com/artifact-registry/pricing)
- Verify that the Cloud Run test and production Activity can run without paid overages before
  deploying either service.
  [Cloud Billing spend caps](https://docs.cloud.google.com/billing/docs/how-to/budgets-spend-caps)
- Use free capacity for encrypted off-host backups and monitoring; provision and test them
  separately.

References: [Actions billing][actions-billing], [Google Cloud Free Tier][free-tier], [budget
controls][budgets], and [Docker Desktop licensing][desktop].

[actions-billing]: https://docs.github.com/en/billing/concepts/product-billing/github-actions
[free-tier]: https://docs.cloud.google.com/free/docs/free-cloud-features
[budgets]: https://docs.cloud.google.com/billing/docs/how-to/budgets
[desktop]: https://docs.docker.com/subscription-billing/desktop-license/
[run-rollback]: https://docs.cloud.google.com/run/docs/rollouts-rollbacks-traffic-migration
