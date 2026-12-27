# Botge (`mrewy/botge`)

![Botge](https://raw.githubusercontent.com/MrewyOrg/Botge/main/assets/botge-banner-christmas-1024x576.jpeg)

[![CI](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev)](https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml)
[![Latest release](https://img.shields.io/github/v/release/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/releases/latest)
[![License](https://img.shields.io/github/license/MrewyOrg/Botge)](https://github.com/MrewyOrg/Botge/blob/main/LICENSE.txt)

[Botge](https://github.com/MrewyOrg/Botge) brings 7TV emotes to Discord. This image is the
self-hostable Rust bot: send and stack emotes in chat, power the Discord Activity, and serve the API
used by the native iPhone, Mac, Android and Windows apps.

## What it does

- **Chat:** stack emotes and images with `/emote-compose` or `+emote`, save and repost 7TV
  compositions with `/emote-stack`, save message text with `/quote`, and use server tools such as
  voice status, `/emote-shortcuts` and `/clear-messages`.
- **Activity API:** backs the Botge Discord Activity, where people browse, compose and manage each
  server's emotes and play Guess.
- **App API (`/app/v1`):** the bearer-only API for the Botge iPhone, Mac, Android and Windows apps.
- **Science emotes (optional):** `/quantum-emote` through
  [`mrewy/botge-quantum`](https://hub.docker.com/r/mrewy/botge-quantum), `/react-emote` through
  [`mrewy/botge-chemistry`](https://hub.docker.com/r/mrewy/botge-chemistry), `/path-emote` and
  `/gauge-emote` through [`mrewy/botge-analysis`](https://hub.docker.com/r/mrewy/botge-analysis),
  `/robot-emote` through [`mrewy/botge-robotics`](https://hub.docker.com/r/mrewy/botge-robotics),
  and `/orbit-emote` through [`mrewy/botge-orbital`](https://hub.docker.com/r/mrewy/botge-orbital).

## Quick start

You need Docker with Compose v2 and a Discord application with a bot token. Turn on the **Server
Members Intent** in the application's Bot settings.

```sh
git clone https://github.com/MrewyOrg/Botge && cd Botge
cp .env.example .env # set APP_ID and DISCORD_TOKEN
cp botge.example.config.jsonc botge.config.json
docker compose up -d # nginx and the bot
docker compose exec botge /app/botge --healthcheck
```

Add features by combining Compose overlays, for example
`docker compose -f compose.yaml -f compose.activity.yaml up -d`:

- `compose.activity.yaml`: the Activity and app API on `127.0.0.1:3080`
- `compose.quantum.yaml`: the `mrewy/botge-quantum` sidecar for `/quantum-emote`
- `compose.chemistry.yaml`: the `mrewy/botge-chemistry` sidecar for `/react-emote`
- `compose.analysis.yaml`: the `mrewy/botge-analysis` sidecar for `/path-emote` and `/gauge-emote`
- `compose.robotics.yaml`: the `mrewy/botge-robotics` sidecar for `/robot-emote`
- `compose.orbital.yaml`: the `mrewy/botge-orbital` sidecar for `/orbit-emote`
- `compose.build.yaml`: builds the images locally instead of pulling them

## Key environment variables

- `DISCORD_TOKEN` and `APP_ID` (required): the Discord bot token and application ID.
- `DISCORD_ACTIVITY_CLIENT_SECRET` and `DISCORD_ACTIVITY_PUBLIC_KEY`: turn on the signed Activity
  API on port `3080`.
- `BOTGE_APP_API`: set `true` to turn on the `/app/v1` routes for the iPhone, Mac, Android and
  Windows apps.
- `BOTGE_ENABLE_PREFIX_COMPOSE`: set `true` for `+emote` prefix composition (needs the Message
  Content Intent).
- `BOTGE_QUANTUM_URL` and `BOTGE_QUANTUM_SECRET`: point the bot at the quantum sidecar for
  `/quantum-emote`.
- `BOTGE_CHEMISTRY_URL` and `BOTGE_CHEMISTRY_SECRET`: point the bot at the chemistry sidecar for
  `/react-emote`.
- `BOTGE_ANALYSIS_URL` and `BOTGE_ANALYSIS_SECRET`: point the bot at the analysis sidecar for
  `/path-emote` and `/gauge-emote`.
- `BOTGE_ROBOTICS_URL` and `BOTGE_ROBOTICS_SECRET`: point the bot at the robotics sidecar for
  `/robot-emote`.
- `BOTGE_ORBITAL_URL` and `BOTGE_ORBITAL_SECRET`: point the bot at the orbital sidecar for
  `/orbit-emote`.

The [configuration guide](https://mrewyorg.github.io/Botge/hosting/configuration/) lists every
option in `.env` and `botge.config.json`.

## Image details

- **Platforms:** `linux/amd64`, `linux/arm64`
- **Tags:** `latest` is the release currently in production, immutable `X.Y.Z` tags name each
  release, and `pr-<number>-<sha>` tags are release candidates. Pin an `@sha256` digest for
  reproducible deploys.
- **Base:** Docker Hardened Alpine (`dhi.io/alpine-base`), a static musl Rust binary and FFmpeg for
  animated WebP and GIF output.
- **Security:** runs as non-root `botge` (UID `1000`) and works with a read-only root filesystem.
- **Supply chain:** published with SPDX SBOMs and signed build provenance.
- **Storage:** an embedded `redb` database in `/app/data`; mount a volume there.
- **Healthcheck:** `/app/botge --healthcheck` checks the internal listener on `127.0.0.1:3081`.
  Never publish port `3081`.

## Documentation

- [Botge documentation](https://mrewyorg.github.io/Botge/)
- [Quick Start](https://mrewyorg.github.io/Botge/getting-started/quick-start/)
- [Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/), including `botge-control` for
  provisioning, rollbacks, backups and self-update
- [Source on GitHub](https://github.com/MrewyOrg/Botge), MIT License
