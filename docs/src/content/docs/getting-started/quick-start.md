---
title: Quick Start
description: Run Botge locally with Docker Compose in a few minutes.
sidebar:
  order: 2
---

Run a local Botge instance using Docker Compose and the example configuration files in the
repository root.

## Prerequisites

- Docker Engine or Docker Desktop with Compose v2
- A Discord application and bot token from the
  [Discord Developer Portal](https://discord.com/developers/applications)

## 1. Configure Discord intents

In your Discord application's **Bot** settings:

- Enable **Server Members Intent** (required so Botge can check Activity and server permissions).
- Enable **Message Content Intent** only if you plan to set `BOTGE_ENABLE_PREFIX_COMPOSE=true` for
  the `+emote` message shortcut.

## 2. Create `.env` and `botge.config.json`

Copy the example files from the repository root:

```bash
cp .env.example .env
cp botge.example.config.jsonc botge.config.json
```

Set `APP_ID` and `DISCORD_TOKEN` in `.env`, then review `botge.config.json`:

```json
{
  "general": {
    "use7TVGlobalEmotes": false,
    "use7TVPersonalEmotes": false,
    "use7TVAddedEmotes": false
  }
}
```

All 7TV provider switches default to `false`. Review the [Terms of Service](/Botge/legal/terms/)
before enabling any provider feeds.

## 3. Start the stack

Start nginx and the Rust bot container:

```bash
docker compose up -d
```

To enable optional overlays, combine Compose files:

```bash
docker compose -f compose.yaml -f compose.activity.yaml up -d
```

Available overlays are `compose.activity.yaml`, `compose.quantum.yaml`, `compose.chemistry.yaml`,
`compose.analysis.yaml`, `compose.robotics.yaml`, `compose.orbital.yaml`, and `compose.build.yaml`
(build images locally).

## 4. Verify health

The private health listener binds to `127.0.0.1:3081` inside the bot container:

```bash
docker compose exec botge /app/botge --healthcheck
docker compose exec botge wget -S --spider http://127.0.0.1:3081/healthz
```

`/readyz` returns HTTP `204` once the Discord gateway reports Ready/Resumed, and `503` while
connecting or reconnecting. See [Self-Hosting & Ops](/Botge/hosting/) for production VM setup,
`botge-control`, and backups.
