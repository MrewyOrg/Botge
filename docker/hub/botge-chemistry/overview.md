# Botge chemistry sidecar (`mrewy/botge-chemistry`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-1024x576.png)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![Docker pulls](https://img.shields.io/docker/pulls/mrewy/botge-chemistry)](https://hub.docker.com/r/mrewy/botge-chemistry)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

An optional CPU-only [RDKit](https://www.rdkit.org/) sidecar for
[Botge](https://github.com/MrewyOrg/Botge), the 7TV emote bot for Discord. It powers `/react-emote`:
two emotes map onto a curated 32-molecule organic atlas, a bimolecular reaction runs under the
chosen condition, and the product picks the emote that comes out, with an optional 2D skeletal
reaction diagram. Pairs that can't react get a functional-group explanation instead of a fake
reaction.

## Usage

Run it next to [`mrewy/botge`](https://hub.docker.com/r/mrewy/botge) with the
`compose.chemistry.yaml` overlay from the Botge repository:

```sh
docker compose -f compose.yaml -f compose.chemistry.yaml up -d
```

The overlay sets `BOTGE_CHEMISTRY_URL=http://chemistry:3091` on the bot. The bot starts normally if
the sidecar is offline.

## Configuration

- `BOTGE_CHEMISTRY_SECRET` (required): shared bearer token, checked in constant time on every route
  but `/healthz`. Set the same value on the bot. The sidecar refuses to start when it is empty.
- `BOTGE_SIDECAR_DOCS` (default off): set to `1` to serve `/docs` and `/openapi.json` for debugging.
- `BOTGE_CHEMISTRY_IMAGE` (default `mrewy/botge-chemistry`): Compose override for a tag or `@sha256`
  digest.

## Endpoints (port `3091`)

- `GET /healthz`: unauthenticated health check, returns `{"status": "ok", "backend": "rdkit-cpu"}`.
- `POST /v1/react`: takes two atlas reactants, a `condition` (`auto`, `heat`, `acid`, `base` or
  `palladium`) and the server's emote pool sizes. It returns either `"outcome": "reacted"` with the
  product (SMILES, formula, molecular weight, InChIKey, chosen pool indices and an optional PNG
  diagram) or `"outcome": "no_reaction"` with the reason and a condition hint.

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
- [Chemistry science and proofs](https://mrewyorg.github.io/Botge/science/chemistry/)
- [Source on GitHub](https://github.com/MrewyOrg/Botge/tree/main/chemistry), MIT License
