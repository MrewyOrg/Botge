# Production contracts

Implementation requirements live here. Use the wiki for
[hosting](https://github.com/MrewyOrg/Botge/wiki/Hosting) and
[operations](https://github.com/MrewyOrg/Botge/wiki/Operations), and the
[workflow guide](../.github/workflows/README.md) for CI and approval rules.

## Deployment and readiness

### Rust bot on the VM

Install and update `/usr/local/bin/botge-control` (see [docs/BOTGE_CONTROL.md](BOTGE_CONTROL.md))
before the first digest deployment. Image deployments do not update host binaries or instance
configs.

The `botge-control` socket handler receives the approved digest, verifies Compose uses `BOTGE_IMAGE`
(or `BOTGE_QUANTUM_IMAGE` / `BOTGE_CHEMISTRY_IMAGE`), waits for readiness, and checks the running
image reference and health. It atomically saves the reference and up to five prior verified digests
in `state.json`; `up` and digest-free `deploy` reuse the pinned digest. If the candidate fails to
start or become healthy, the handler automatically restores the previously saved digest, streams the
result, and returns `error`. Previous images remain available for `botge-control rollback`. Pass
`--unpinned` explicitly to pull `:latest` without a pin.

The private listener defaults to `127.0.0.1:3081` and starts without Activity credentials:

| Endpoint   | Meaning                                                                          |
| ---------- | -------------------------------------------------------------------------------- |
| `/healthz` | The process responds; stays successful during Discord reconnects.                |
| `/readyz`  | HTTP 204 after Discord Ready/Resumed; 503 before readiness or during reconnects. |
| `/metrics` | Prometheus text counters since the process started.                              |

`/metrics` reports Discord commands by name, compositions by outcome (`image`, `rejected`, `busy`,
`error`), quantum emote sidecar sample outcomes (`botge_quantum_samples_total{outcome}`), chemistry
sidecar reaction outcomes (`botge_chemistry_reactions_total{outcome}`), a render-time histogram for
successful compositions, Activity API responses by route and status, 7TV event stream reconnects,
gateway readiness, and the running version. Labels come from fixed sets, so the series count stays
bounded. Counters reset on restart. No metrics service is required; read it from the host with
`docker compose exec botge wget -qO- http://127.0.0.1:3081/metrics`, or point a self-hosted
Prometheus at it on a private network.

Compose runs `--healthcheck` against `/readyz` every ten seconds, with a two-second request timeout,
a 30-second startup grace period, and six consecutive failures before marking the container
unhealthy. Unhealthy status alone does not restart it. The Activity API's `/healthz` checks HTTP
availability separately. These checks do not verify providers, rendering, storage, or voice
playback.

### Go Activity origin on Cloud Run

The release workflow qualifies the Go image before production approval and publishes the tested
digest to Artifact Registry after approval. Cloud Run probes `/healthz` to start the revision. An
administrator enables public invocation on the service so Discord's signed content requests can
reach it. See the
[Activity deployment settings](../.github/workflows/README.md#activity-deployment-on-cloud-run).

Use the Cloud Run hostname for the Discord `/` mapping and the VM's
[API HTTPS endpoint](../activity/README.md#api-https-endpoint) for `/botge-api`. Verify a cold
launch, assets, catalog history, and voice settings through Discord. On a broken launch or sustained
origin errors, [send traffic back to the last known-good revision][run-rollback]. If the mapping
changed during the cutover, restore its previous working target. Keep the corresponding image digest
available in Artifact Registry and check with a fresh Activity launch after recovery.

## Backups and recovery

Operator targets: an encrypted off-host backup daily, 30 days of retention, an owner for failures,
and a restore exercise at least quarterly and after storage or schema changes. Keep the image digest
and configuration with recovery records; store credentials separately. Scheduling, off-host storage,
and host-level restore drills require operator setup.

Run `sudo botge-control --instance <name> backup NEW_DIRECTORY` on the host (or
`.venv/bin/botge-dev ops backup-compose NEW_DIRECTORY` in a local dev checkout). The parent
directory must exist; the destination must not. Backup, restore, and import require the container
database directory to resolve to `/app/data`: use the image default or that explicit absolute path.
Backup inspects the running container; restore and import check Compose configuration and the target
container. Unsupported data-directory or working-directory overrides are rejected before stopping
Botge when visible in the preflight. The command shares the deployment lock, stops Botge, copies
redb, verifies all tables read-only with the running image, and writes `SHA256SUMS` and `image-id`.
Even on failure, it restarts the original container. Upload successful backups to encrypted off-host
storage. The command does not schedule, upload, or delete backups.

The database records its schema version in a `meta` table. A database or backup without the marker
predates it and is read as version 1; the bot stamps it on the next start. Startup and
`--verify-database` reject a version the image does not support and leave the file unchanged, so
restore a backup only with an image that reads its version. Older images ignore the marker. The
catalog history tables are additive. An older database can open without them. If an older image
writes the managed catalog during rollback, restores from history require a new managed edit to
record the current state.

The personal quote table is additive and stores quote names and text with their owners' Discord IDs.
Startup and backup verification reject a missing quote table when the database has a saved quote
revision counter. Backup verification also checks quote lookup keys and record revisions.

The saved emote stack table is additive. Startup and backup verification reject a missing table
after the first stack revision. Backup verification checks library keys, capacity, recipe
validation, and the recorded revisions.

To restore:

1. Run `sudo botge-control --instance <name> restore <backup-dir> --start`, which verifies
   `SHA256SUMS`, acquires the maintenance lock, stops Botge, installs `botge.redb` into `/app/data`
   with `0600` UID/GID `1000` ownership, runs `--verify-database`, and starts Botge.
2. Never remove the volume to restore data. Use a separate test application to check guild settings,
   added emotes, rendering, and voice selection, and synthetic quotes to check quote persistence,
   owner access, and deletion.

For image rollback, run `botge-control rollback botge` (or
`botge-control deploy botge sha256:PREVIOUS_DIGEST`) through the control client. The same digest and
readiness checks apply. Preserve failure logs and check database compatibility: rolling back an
image does not undo database writes or migrations.

## Dependency security

Dependency review, npm/Cargo audits, and Docker Scout block critical vulnerabilities. Scout checks
both Rust image platforms, including unfixed findings. Cargo maintenance warnings and advisories
without severity scores are informational. Scanner errors fail checks. Full audits run weekly and on
demand; see the workflow guide for PR triggers. Exceptions need an advisory ID, affected path,
reachability evidence, owner, expiry, and follow-up fix.

### Findings requiring triage

The 2026-11-12 full-lockfile audit recorded 17 Rust vulnerability entries and five maintenance
warnings, including older TLS, voice-buffer, and cryptography dependencies. This is a dated
inventory, not a current audit result. Trace affected packages with `cargo tree -i PACKAGE@VERSION`,
including `--target all` and production feature selections. Lockfile findings alone do not prove
runtime reachability. `cargo audit --json` applies the repository's critical-only policy.

The pinned Discord Activity SDK 2.5.0 uses Zod 3, affected by the high-severity
[collection validation denial of service](https://github.com/advisories/GHSA-mrhx-c7xc-m3w5). The
advisory identifies Zod 4.6.6 as patched; overriding the SDK's dependency across a major version
requires compatibility validation. This remains informational under the critical-only policy.
Lower-severity tooling findings also remain visible in npm audit.

## Monitoring and repository controls

Monitor readiness, restarts, disk space, backup age, and deployment/audit failures. Assign an owner,
configure a notification destination, and test delivery. Monitoring and backup destinations must fit
the cost policy below.

The main ruleset requires `Security / Dependency review`, `Security / Dependency audit (npm)`, and
`Security / Dependency audit (cargo)` alongside existing checks and the approved `production`
deployment. New checks remain pending until the workflows are pushed and run. Actions allowlists
include Scout; default tokens remain read-only and cannot approve PRs.

Dependabot security-update PRs, notifications, and backup scheduling still need operator setup.
Independent review requires another trusted maintainer; single-owner CODEOWNERS and self-reviewable
production approval do not provide separation of duties.

## Cost policy

All project tooling and services must remain free to use without trial credits or paid overages:

- Use Compose on existing hardware or a verified free-tier host. Docker Desktop's free license must
  cover the use; Docker Engine is an alternative.
- Keep the repository public and use standard GitHub-hosted runners. Avoid larger runners and paid
  build services. Stay within included cache/artifact storage and verify account spending controls.
  The iOS job uses the standard `xcode-27` runner (the preview image with Xcode 27), which is free
  for public repositories; never switch it to its paid larger variant.
- Build the iOS app with a free Apple ID: Xcode signs it for your own devices, and each install
  expires after seven days. Do not depend on the paid Apple Developer Program.
- Keep Docker Hub and the enabled Scout repository within their free entitlements. Retain rollback
  images without enabling paid registry features.
- Keep Activity candidates in Artifact Registry within the billing account's shared 0.5 GiB-month
  storage allowance and verify transfer costs. Configure cleanup for superseded candidate tags and
  preserve digests used by deployments and rollback. Co-locate any future runtime with its registry.
  [Artifact Registry pricing](https://cloud.google.com/artifact-registry/pricing)
- Verify that the Cloud Run test and production Activity can run without paid overages before
  deploying either service. A zero-dollar Cloud Run spend cap can pause the service on usage that
  would be covered by free-tier credits. Google bills overages incurred before a cap takes effect.
  [Cloud Billing spend caps](https://docs.cloud.google.com/billing/docs/how-to/budgets-spend-caps)
- Use free capacity for encrypted off-host backups and monitoring; provision and test them
  separately.

A free `gcloud` CLI does not make its resources free. Verify VM eligibility, disks, IP addresses,
network traffic, and snapshots against current Free Tier terms. Voice and media can consume outbound
allowances. Budget alerts are not spending caps; verify any enforced controls and their coverage.
Use existing local hardware if hosted resources cannot remain within verified free limits.

References: [Actions billing][actions-billing], [Google Cloud Free Tier][free-tier], [budget
controls][budgets], and [Docker Desktop licensing][desktop].

[actions-billing]: https://docs.github.com/en/billing/concepts/product-billing/github-actions
[free-tier]: https://docs.cloud.google.com/free/docs/free-cloud-features
[budgets]: https://docs.cloud.google.com/billing/docs/how-to/budgets
[desktop]: https://docs.docker.com/subscription-billing/desktop-license/
[run-rollback]: https://docs.cloud.google.com/run/docs/rollouts-rollbacks-traffic-migration
