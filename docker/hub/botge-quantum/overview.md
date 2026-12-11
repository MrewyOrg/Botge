# Botge quantum sidecar (`mrewy/botge-quantum`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-1024x576.png)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![Docker pulls](https://img.shields.io/docker/pulls/mrewy/botge-quantum)](https://hub.docker.com/r/mrewy/botge-quantum)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

An optional CPU-only sidecar for [Botge](https://github.com/MrewyOrg/Botge), the 7TV emote bot for
Discord. It powers `/quantum-emote`: a simulated Q# spectral Bell circuit runs a single shot, and
the measured result picks a base emote and an overlay emote to stack. There is no classical
fallback.

## Usage

Run it next to [`mrewy/botge`](https://hub.docker.com/r/mrewy/botge) with the `compose.quantum.yaml`
overlay from the Botge repository:

```sh
docker compose -f compose.yaml -f compose.quantum.yaml up -d
```

The overlay sets `BOTGE_QUANTUM_URL=http://quantum:3090` on the bot. The bot starts normally if the
sidecar is offline.

## Configuration

- `BOTGE_QUANTUM_SECRET` (required): shared bearer token for every route but `/healthz`. Set the
  same value on the bot. The sidecar refuses to start when it is empty.
- `BOTGE_SIDECAR_DOCS` (default off): set to `1` to serve `/docs` and `/openapi.json` for debugging.
- `QDK_PYTHON_TELEMETRY` (default `none`): keeps QDK telemetry off.
- `BOTGE_QUANTUM_IMAGE` (default `mrewy/botge-quantum`): Compose override for a tag or `@sha256`
  digest.

## Endpoints (port `3090`)

- `GET /healthz`: unauthenticated health check, returns `{"status": "ok", "backend": "cpu"}`.
- `POST /v1/entangle`: takes `base_pool_size` (2 to 1024), `overlay_pool_size` (2 to 128) and
  `steps` (1 to 6, default 3) within a 16-qubit budget, and returns the chosen `base_index` and
  `overlay_index`.

## Image details

- **Platforms:** `linux/amd64`, `linux/arm64`
- **Tags:** `latest` is the image currently in production, immutable `X.Y.Z` tags name the image in
  each Botge release, and `pr-<number>-<sha>` tags are release candidates.
- **Base:** Docker Hardened Python 3.15 (`dhi.io/python`), CPU only
- **Security:** runs as non-root `65532:65532`, built for a read-only root filesystem with a `32m`
  `/tmp` tmpfs and a `256m` memory limit
- **Supply chain:** published with SPDX SBOMs and signed build provenance

## Documentation

- [Quantum and chemistry emotes](https://mrewyorg.github.io/Botge/user-guide/quantum-and-chemistry/)
- [Quantum science and proofs](https://mrewyorg.github.io/Botge/science/quantum/)
- [Source on GitHub](https://github.com/MrewyOrg/Botge/tree/main/quantum), MIT License
