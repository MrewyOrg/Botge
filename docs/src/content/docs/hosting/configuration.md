---
title: Configuration & Overlays
description: Environment variables, botge.config.json, Compose overlays, and Discord portal setup.
sidebar:
  order: 2
---

## Environment variables (`.env`)

### Core bot

| Variable                  | Default       | Description                                  |
| ------------------------- | ------------- | -------------------------------------------- |
| `APP_ID`                  | —             | Discord app ID (required for Activity API)   |
| `DISCORD_TOKEN`           | —             | Discord bot token                            |
| `HEALTH_BIND_HOST`        | `127.0.0.1`   | Internal health/metrics host on port `3081`  |
| `BOTGE_DATA_DIR`          | `data`        | `redb` dir (`/app/data` in Compose)          |
| `BOTGE_REGISTER_COMMANDS` | `false`       | Register commands on start (`true` in image) |
| `LOCAL_CACHE_BASE`        | unset         | `http://nginx:80` in Compose                 |
| `BOTGE_IMAGE`             | `mrewy/botge` | Pinned digest set by `botge-control`         |

Never publish port `3081` publicly.

### Prefix shortcut

- `BOTGE_ENABLE_PREFIX_COMPOSE=true`: Enables the `+emote` chat shortcut. Requires the **Message
  Content Intent** in the Discord Developer Portal.

### Activity & apps

| Variable                         | Default     | Description                                |
| -------------------------------- | ----------- | ------------------------------------------ |
| `DISCORD_ACTIVITY_CLIENT_SECRET` | —           | OAuth client secret (enables API with key) |
| `DISCORD_ACTIVITY_PUBLIC_KEY`    | —           | Discord application Ed25519 public key     |
| `ACTIVITY_BIND_HOST`             | `127.0.0.1` | Activity API bind host on port `3080`      |
| `BOTGE_APP_API`                  | `false`     | Enable `/app/v1` bearer routes for apps    |

Use `ACTIVITY_BIND_HOST=0.0.0.0` inside Docker when using `compose.activity.yaml`.
`BOTGE_APP_API=true` only takes effect when the Activity API is enabled (`APP_ID`,
`DISCORD_ACTIVITY_CLIENT_SECRET`, and `DISCORD_ACTIVITY_PUBLIC_KEY` are all set). Native apps must
sign in through the same Discord application (`APP_ID`): `/app/v1` accepts only tokens Discord
issued to that application with the `identify` scope.

### Science sidecars

| Variable                 | Default                 | Description                            |
| ------------------------ | ----------------------- | -------------------------------------- |
| `BOTGE_QUANTUM_URL`      | unset                   | URL (`compose.quantum.yaml` sets it)   |
| `BOTGE_QUANTUM_IMAGE`    | `mrewy/botge-quantum`   | Pinned digest for quantum sidecar      |
| `BOTGE_QUANTUM_SECRET`   | unset                   | Bearer secret; the sidecar needs it    |
| `BOTGE_CHEMISTRY_URL`    | unset                   | URL (`compose.chemistry.yaml` sets it) |
| `BOTGE_CHEMISTRY_IMAGE`  | `mrewy/botge-chemistry` | Pinned digest for chemistry sidecar    |
| `BOTGE_CHEMISTRY_SECRET` | unset                   | Bearer secret; the sidecar needs it    |
| `BOTGE_ANALYSIS_URL`     | unset                   | URL (`compose.analysis.yaml` sets it)  |
| `BOTGE_ANALYSIS_IMAGE`   | `mrewy/botge-analysis`  | Pinned digest for analysis sidecar     |
| `BOTGE_ANALYSIS_SECRET`  | unset                   | Bearer secret; the sidecar needs it    |
| `BOTGE_ROBOTICS_URL`     | unset                   | URL (`compose.robotics.yaml` sets it)  |
| `BOTGE_ROBOTICS_IMAGE`   | `mrewy/botge-robotics`  | Pinned digest for robotics sidecar     |
| `BOTGE_ROBOTICS_SECRET`  | unset                   | Bearer secret; the sidecar needs it    |
| `BOTGE_ORBITAL_URL`      | unset                   | URL (`compose.orbital.yaml` sets it)   |
| `BOTGE_ORBITAL_IMAGE`    | `mrewy/botge-orbital`   | Pinned digest for orbital sidecar      |
| `BOTGE_ORBITAL_SECRET`   | unset                   | Bearer secret; the sidecar needs it    |

The bot still starts when any sidecar is offline; only the corresponding slash command reports it
unavailable. Each sidecar refuses to start without its secret. `botge-control stack enable` writes a
random secret to the instance `.env` when it has none; on other hosts, set it before enabling the
stack. Botge logs a warning at startup when a sidecar URL is set without its secret.

## `botge.config.json`

Provider switches live in `botge.config.json` (mounted read-only at `/app/botge.config.json` in
Compose). All general boolean switches default to `false`:

```json
{
  "general": {
    "use7TVGlobalEmotes": false,
    "use7TVPersonalEmotes": false,
    "use7TVAddedEmotes": false
  },
  "$schema": "botge.config.schema.json"
}
```

Review the [Terms of Service](/Botge/legal/terms/) before enabling provider feeds.

## Compose overlays

| File                     | Purpose                                                      |
| ------------------------ | ------------------------------------------------------------ |
| `compose.yaml`           | Core stack: `nginx` cache (`128m`) and `botge` (`512m`)      |
| `compose.build.yaml`     | Build images locally instead of pulling from registry        |
| `compose.activity.yaml`  | Expose loopback Activity HTTP API on port `3080`             |
| `compose.quantum.yaml`   | Add CPU-only Q# FastAPI sidecar (`quantum:3090`)             |
| `compose.chemistry.yaml` | Add CPU-only RDKit FastAPI sidecar (`chemistry:3091`)        |
| `compose.analysis.yaml`  | Add CPU-only path-integral FastAPI sidecar (`analysis:3092`) |
| `compose.robotics.yaml`  | Add CPU-only MuJoCo compose sidecar (`robotics:3093`)        |
| `compose.orbital.yaml`   | Add CPU-only three-body LogH sidecar (`orbital:3094`)        |

## Discord Developer Portal setup

1. Enable **Server Members Intent** under **Bot**.
2. Enable **Message Content Intent** only if `BOTGE_ENABLE_PREFIX_COMPOSE=true`.
3. For the Activity, map `/` to the Cloud Run Go origin hostname and `/botge-api` to your bot API's
   public HTTPS endpoint.
4. Under **OAuth2 -> Redirects**, register `https://127.0.0.1` as the **first** redirect, ahead of
   any native app redirect; otherwise Activity authorization fails (see
   [redirect order](/Botge/development/activity/#discord-oauth2-redirects)).
