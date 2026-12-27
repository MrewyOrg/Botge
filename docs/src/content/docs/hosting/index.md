---
title: Self-Hosting & Ops
description: Deploy, configure, monitor, and back up your own Botge instance.
sidebar:
  order: 1
---

Choose between local Docker Compose for quick self-hosting or `botge-control` for a hardened
rootless Docker VM deployment.

## Deployment options

- **Local Docker Compose**: Run `compose.yaml` with optional overlays (`compose.activity.yaml`,
  `compose.quantum.yaml`, `compose.chemistry.yaml`, `compose.analysis.yaml`,
  `compose.robotics.yaml`, `compose.orbital.yaml`, `compose.build.yaml`). See
  [Configuration](/Botge/hosting/configuration/).
- **Production VM (`botge-control`)**: Provision a Debian 12/13 or Ubuntu 24.04 LTS host with
  rootless Docker, systemd socket activation, digest-pinned deploys, and automatic rollbacks. See
  [botge-control Setup](/Botge/hosting/botge-control/).

## Cost policy

All project tooling and services must remain free to use without trial credits or paid overages. See
[Production Contracts](/Botge/hosting/production-contracts/#cost-policy) for the full list of
free-tier constraints covering GitHub Actions (`xcode-27` standard runner), Apple ID 7-day signing,
Docker Hub/Scout, Artifact Registry, and Cloud Run.

## Guides

- [Configuration & Overlays](/Botge/hosting/configuration/)
- [botge-control Setup](/Botge/hosting/botge-control/)
- [Production Contracts & Cost Policy](/Botge/hosting/production-contracts/)
- [GitHub Backup & Recovery](/Botge/hosting/github-backup/)
- [Resource Usage & Limits](/Botge/hosting/resource-usage/)
