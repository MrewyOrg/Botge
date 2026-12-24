---
title: botge-control Setup
description: Provision and manage rootless Docker Botge hosts with botge-control.
sidebar:
  order: 3
---

Run Botge on a Debian 12/13 or Ubuntu 24.04 LTS host with rootless Docker. Local or remote accounts
control each isolated stack through a systemd-activated Unix socket using the compiled
`botge-control` binary (`crates/botge-control`).

## Install

Download the attested OCI artifact layers from GitHub Packages (`ghcr.io/mrewyorg/botge-control`),
verify both the SHA-256 checksum and the GitHub build-provenance attestation, and install to
`/usr/local/bin/botge-control`:

```bash
ARCH=$(dpkg --print-architecture) # amd64 or arm64
PKG="mrewyorg/botge-control"
TOK=$(curl -fsSL \
  "https://ghcr.io/token?service=ghcr.io&scope=repository:${PKG}:pull" | jq -r .token)
MANIFEST=$(curl -fsSL -H "Authorization: Bearer ${TOK}" \
  -H "Accept: application/vnd.oci.image.manifest.v1+json" \
  "https://ghcr.io/v2/${PKG}/manifests/latest")
for f in "botge-control-linux-${ARCH}" SHA256SUMS botge-control.intoto.jsonl; do
  DIGEST=$(jq -r --arg f "$f" \
    '.layers[] | select(.annotations["org.opencontainers.image.title"] == $f) | .digest' \
    <<< "$MANIFEST")
  curl -fsSL -H "Authorization: Bearer ${TOK}" \
    -o "$f" "https://ghcr.io/v2/${PKG}/blobs/${DIGEST}"
done
sha256sum --ignore-missing -c SHA256SUMS
gh attestation verify "botge-control-linux-${ARCH}" \
  --bundle botge-control.intoto.jsonl \
  --repo MrewyOrg/Botge \
  --signer-workflow MrewyOrg/Botge/.github/workflows/_release-deploy.yml
sudo install -o root -g root -m 0755 "botge-control-linux-${ARCH}" /usr/local/bin/botge-control
```

## Provision an instance

Use a dedicated VM: `setup` removes conflicting Docker packages, disables system-wide Docker,
configures official Docker and GitHub CLI APT repositories, creates an isolated control account with
rootless Docker, embeds canonical Compose and nginx files, and activates the systemd socket:

```bash
sudo /usr/local/bin/botge-control setup botge --stacks activity
```

Pass `--uid <UID>` to pin a specific UID, or
`--stacks activity,quantum,chemistry,analysis,robotics,orbital` to enable optional overlays.
Instance paths for `<name>`:

- Config: `/etc/botge-control/<name>.toml`
- Control user home & app dir: `/var/lib/botge-control/<name>/botge`
- Control socket: `/run/botge-control/<name>.sock` (group `<name>_trigger`, mode `0660`)
- Systemd units: `botge-control-<name>.socket` and `botge-control-<name>@.service`

Edit `.env` and `botge.config.json` in `/var/lib/botge-control/<name>/botge` before starting Botge.
`setup` and `stack sync` preserve `.env`, `botge.config.json`, and `compose.override.yaml`.

## Socket operations (`<name>_trigger` / CI)

Grant another local or SSH account socket access without granting Docker or sudo access:

```bash
sudo /usr/local/bin/botge-control --instance botge access grant USERNAME
```

Socket commands communicate over `/run/botge-control/<name>.sock` (override with `--socket` or
`BOTGE_CONTROL_SOCKET`) using versioned NDJSON (`--json` for raw output):

```bash
botge-control --instance botge up
botge-control --instance botge status
botge-control --instance botge deploy botge sha256:...
botge-control --instance botge rollback botge
botge-control --instance botge logs botge --lines 100
botge-control --instance botge prune
botge-control --instance botge stop
```

`deploy` verifies Compose image resolution and container health before updating `state.json`
(retaining the last 5 verified digests). Every deploy uses a digest: calling `deploy <service>`
without one re-applies the pinned digest, and is refused when nothing is pinned. A failed deploy
automatically rolls back to the previous verified image with the same image and health checks. If
that rollback also fails, `botge-control` stops the service and the command exits non-zero.

Each `rollback <service>` steps one image further back through the verified history, so running it
twice from the newest image lands on the third newest. `rollback <service> --to sha256:...` accepts
only a digest from that history; deploy any other digest with `deploy`. A rollback pins the image
without reordering the history. The next `deploy` puts its image at the front with the rolled-back
image right behind it, and moves the images you rolled away from to the back, so the following
`rollback` returns to what ran before that deploy.

## Root administration

```bash
sudo botge-control --instance botge stack enable quantum
sudo botge-control --instance botge stack disable quantum
sudo botge-control --instance botge stack sync
sudo botge-control --instance botge inspect
sudo botge-control --instance botge backup /var/backups/botge-2026-12-01
sudo botge-control --instance botge restore /var/backups/botge-2026-12-01 --start
sudo botge-control --instance botge import-data /path/to/existing/data
sudo botge-control self-update
sudo botge-control refresh-units
sudo botge-control teardown botge
```

`stack enable quantum` (or `chemistry` / `analysis` / `robotics` / `orbital`) also writes a random
`BOTGE_QUANTUM_SECRET` (or `BOTGE_CHEMISTRY_SECRET` / `BOTGE_ANALYSIS_SECRET` /
`BOTGE_ROBOTICS_SECRET`) to the instance `.env` when it has no value, and keeps an existing one.
`stack enable` and `stack disable` take the control lock, so they wait for no deploy: one that is
running makes them fail with "Another control operation is active."

`stack disable` stops and removes the sidecar's containers before it removes the stack from the
config. If they cannot be stopped, the stack stays enabled. Run `up` afterwards so Botge picks up
the change.

`restore` verifies the backup in a throwaway container before it stops Botge, so a corrupt backup
leaves the bot running on its live database. It then keeps the replaced database as
`botge.redb.pre-restore` beside `botge.redb`; each restore overwrites that one copy. If installing
the backup or verifying the installed copy fails, `restore` puts the previous database back (and
starts Botge again with `--start`), so running `restore` again never replaces that copy with the
rejected one.

## Post-quantum security

`botge-control` includes optional hybrid post-quantum encryption and signing (`crates/botge-pqc`,
pairing `X25519` + `ML-KEM-768` and `Ed25519` + `ML-DSA-65`). See
[Post-Quantum Control-Plane Cryptography](/Botge/science/pqc/) for the formal proofs.

### Key layout

- Root-only `/etc/botge-control/<name>.pqc/` (`0700`): `kem.secret.json` (`0600`), `kem.public.json`
  (`0644`), `sig.secret.json` (`0600`), `sig.public.json` (`0644`), and `audit-sig.public.json`
  (`0644`).
- Control-user `<app_dir>/.pqc/` (`0700`): `audit-sig.secret.json` (`0600`), used to sign
  `<app_dir>/state.chain.json` after deploys and rollbacks.

### Commands

```bash
# Instance key management and audit log (root only)
sudo botge-control --instance botge pqc keygen
sudo botge-control --instance botge pqc key-inspect
sudo botge-control --instance botge pqc audit-init
sudo botge-control --instance botge pqc audit-verify

# Encrypted + signed offline backup and restore
sudo botge-control --instance botge backup /var/backups/botge-pqc --pqc
sudo botge-control --instance botge backup /var/backups/botge-pqc --pqc \
  --pqc-recipient /path/to/kem.public.json
sudo botge-control --instance botge restore /var/backups/botge-pqc --start \
  --pqc-key /etc/botge-control/botge.pqc/kem.secret.json \
  --pqc-signer /etc/botge-control/botge.pqc/sig.public.json

# Release co-signing (operator / CI; does not require root)
botge-control pqc keygen-release --public-out release.pub.json --seed-out release.seed
BOTGE_CONTROL_PQC_SIGNING_KEY="$(cat release.seed)" \
  botge-control pqc sign-release --sums SHA256SUMS --out SHA256SUMS.pqc.sig

# Self-update with pinned PQC release trust store
sudo botge-control self-update --pqc-trust-store /etc/botge-control/release-trust.json
# During rollout before a release carries SHA256SUMS.pqc.sig:
sudo botge-control self-update --pqc-trust-store /etc/botge-control/release-trust.json \
  --allow-legacy-unsigned
```

`inspect` automatically verifies `state.chain.json` against the root-pinned `audit-sig.public.json`
whenever the chain file exists. When rolling out on an existing VM: update `botge-control` first
with `sudo botge-control self-update`, run `pqc keygen` and `pqc audit-init`, and then optionally
configure `BOTGE_CONTROL_PQC_SIGNING_KEY` and pin the release verifying key.

## Cutover from legacy Bash installs

1. Create a verified offline backup of the running instance (`botge-dev ops backup-compose` or copy
   `botge.redb` + `SHA256SUMS`), plus back up `.env`, `botge.config.json`, and any
   `compose.override.yaml`.
2. Run the legacy teardown script (`sudo bash /opt/<name>/botge_control/teardown`).
3. Install `/usr/local/bin/botge-control` and run `sudo botge-control setup <name>`.
4. Restore `.env`, `botge.config.json`, and `compose.override.yaml`, then run
   `sudo botge-control --instance <name> restore <backup-dir> --start`.
