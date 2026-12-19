# Botge analysis sidecar (`mrewy/botge-analysis`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-christmas-1024x576.jpeg)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

An optional CPU-only harmonic Euclidean path-integral sidecar for
[Botge](https://github.com/MrewyOrg/Botge), the 7TV emote bot for Discord. It powers `/path-emote`:
start and end catalog emotes map onto `[-2, 2]`, an exact Cholesky Gaussian bridge samples interior
coordinates over `N` Euclidean time slices, and the projected trajectory renders as a strip or
looping animated WebP with an optional worldline and Mehler convergence diagram. It also powers
`/gauge-emote mosaic`, which samples exact 2D SU(3) Wilson plaquettes and lays them out as an emote
mosaic. Sidecar failures report an error instead of faking a result.

## Usage

Run it next to [`mrewy/botge`](https://hub.docker.com/r/mrewy/botge) with the
`compose.analysis.yaml` overlay from the Botge repository:

```sh
docker compose -f compose.yaml -f compose.analysis.yaml up -d
```

The overlay sets `BOTGE_ANALYSIS_URL=http://analysis:3092` on the bot. The bot starts normally if
the sidecar is offline.

## Configuration

- `BOTGE_ANALYSIS_SECRET` (required): shared bearer token, checked in constant time on every route
  but `/healthz`. Set the same value on the bot. The sidecar refuses to start when it is empty.
- `BOTGE_SIDECAR_DOCS` (default off): set to `1` to serve `/docs` and `/openapi.json` for debugging.
- `BOTGE_ANALYSIS_IMAGE` (default `mrewy/botge-analysis`): Compose override for a tag or `@sha256`
  digest.

## Endpoints (port `3092`)

- `GET /healthz`: unauthenticated health check, returns `{"status": "ok", "backend": "numpy-cpu"}`.
- `POST /v1/path-integral`: accepts `pool_size` (`2..=1024`), `start_index`, `end_index`, `slices`
  (`2..=14`), `horizon` (`1..=4`), `omega` (`0.5 | 1.0 | 2.0`), optional `seed`, and
  `include_diagram`. Returns the projected `trajectory`, coordinates, dispersion, Mehler prefactor
  ratio, classical and sample actions, discrete and continuum observables, and an optional PNG
  diagram.
- `POST /v1/wilson`: accepts `pool_size` (`2..=1024`), `width` and `height` (`2..=6`, product at
  most `30`), a certified `beta_num`/`beta_den`, and optional `seed`. Returns row-major plaquette
  `tiles` (eigenphases, normalized traces, and `SU(3)` matrices), the ordered `loop_trace`, and
  `mean_trace`.

## Image details

- **Platforms:** `linux/amd64`, `linux/arm64`
- **Tags:** `latest` is the image currently in production, immutable `X.Y.Z` tags name the image in
  each Botge release, and `pr-<number>-<sha>` tags are release candidates.
- **Base:** Docker Hardened Python 3.15 (`dhi.io/python`), CPU only
- **Security:** runs as non-root `65532:65532`, built for a read-only root filesystem with a `32m`
  `/tmp` tmpfs and a `256m` memory limit
- **Supply chain:** published with SPDX SBOMs and signed build provenance

## Documentation

- [Science emotes user guide](https://mrewyorg.github.io/Botge/user-guide/science-emotes/)
- [Analysis science and proofs](https://mrewyorg.github.io/Botge/science/analysis/)
- [Source on GitHub](https://github.com/MrewyOrg/Botge/tree/main/analysis), MIT License
