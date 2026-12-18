# Botge robotics sidecar (`mrewy/botge-robotics`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-christmas-1024x576.jpeg)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

An optional CPU-only MuJoCo sidecar for [Botge](https://github.com/MrewyOrg/Botge), the 7TV emote
bot for Discord. It powers `/robot-emote`: one to four catalog emotes are picked from a bag and
placed on a stage rail. Rust checks the slot map, elbow-up kinematics, and media before the reply is
sent. Sidecar failures report an error instead of faking a result.

## Usage

Run it next to [`mrewy/botge`](https://hub.docker.com/r/mrewy/botge) with the
`compose.robotics.yaml` overlay from the Botge repository:

```sh
docker compose -f compose.yaml -f compose.robotics.yaml up -d
```

The overlay sets `BOTGE_ROBOTICS_URL=http://robotics:3093` on the bot. The bot starts normally if
the sidecar is offline.

## Configuration

- `BOTGE_ROBOTICS_SECRET` (required): shared bearer token, checked in constant time on every route
  but `/healthz`. Set the same value on the bot. The sidecar refuses to start when it is empty.
- `BOTGE_SIDECAR_DOCS` (default off): set to `1` to serve `/docs` and `/openapi.json` for debugging.
- `BOTGE_ROBOTICS_IMAGE` (default `mrewy/botge-robotics`): Compose override for a tag or `@sha256`
  digest.

## Endpoints (port `3093`)

- `GET /healthz`: unauthenticated health check, returns `{"status": "ok", "backend": "mujoco-cpu"}`.
- `POST /v1/compose-rollout`: accepts 1–4 items with a name, overlay flag, and optional sprite, plus
  `animate` and `include_diagram`. Requires `Authorization: Bearer <BOTGE_ROBOTICS_SECRET>`.
