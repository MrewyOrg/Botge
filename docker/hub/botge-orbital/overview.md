# Botge orbital sidecar (`mrewy/botge-orbital`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-christmas-1024x576.jpeg)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

An optional CPU-only chaotic planar three-body sidecar for
[Botge](https://github.com/MrewyOrg/Botge), the 7TV emote bot for Discord. It powers `/orbit-emote`:
three catalog emotes (plus optional trailing overlays up to six tokens) evolve under unsoftened
Newtonian gravity via Mikkola–Tanikawa LogH Yoshida-4 integration across three fixed certified
rational scenarios. Rust verifies energy and angular momentum drift, Sundman inertia floors,
separation, FTLE, and media signatures before sending the reply.

## Usage

Run it next to [`mrewy/botge`](https://hub.docker.com/r/mrewy/botge) with the `compose.orbital.yaml`
overlay from the Botge repository:

```sh
docker compose -f compose.yaml -f compose.orbital.yaml up -d
```

The overlay sets `BOTGE_ORBITAL_URL=http://orbital:3094` on the bot. The bot starts normally if the
sidecar is offline.

## Configuration

- `BOTGE_ORBITAL_SECRET` (required): shared bearer token, checked in constant time on every route
  but `/healthz`. Set the same value on the bot. The sidecar refuses to start when it is empty.
- `BOTGE_SIDECAR_DOCS` (default off): set to `1` to serve `/docs` and `/openapi.json` for debugging.
- `BOTGE_ORBITAL_IMAGE` (default `mrewy/botge-orbital`): Compose override for a tag or `@sha256`
  digest.

## Endpoints (port `3094`)

- `GET /healthz`: unauthenticated health check, returns
  `{"status": "ok", "backend": "logh-yoshida4-cpu"}`.
- `POST /v1/rollout`: accepts 3–6 tokens forming exactly 3 base bodies, `scenario` (`classic`,
  `pythagorean`, or `unstable-lagrange`), `animate`, `include_diagram`, and `size` (`1..=4`).
  Requires `Authorization: Bearer <BOTGE_ORBITAL_SECRET>`.
