---
title: Activity (TypeScript & Go)
description: Browser Activity modules, Go signed origin, and Discord URL mappings.
sidebar:
  order: 3
---

The Discord Activity pairs a TypeScript/SCSS Vite bundle (`activity/src/`) with a signed Go origin
(`activity/server/`) that verifies Discord proxy signatures and embeds the production assets.

## Browser modules (`activity/src/`)

| Module               | Responsibility                                         |
| -------------------- | ------------------------------------------------------ |
| `index.ts`           | Initializes Discord SDK and connects feature modules   |
| `activity-api.ts`    | Queued OAuth session and route request contracts       |
| `features.ts`        | Resolved build flags and guild launch context          |
| `page-navigation.ts` | Catalog, game, and settings navigation                 |
| `catalog/*`          | Parsing, 7TV discovery, tiles, bulk actions, WebSocket |
| `composer/`          | Layer order, composition limits, previews, border      |
| `settings/`          | Voice, catalog history (32 revisions), 7TV policy      |
| `game/*`             | Ticketed WebSocket rooms, blur reveal, scoreboard      |
| `demo/`              | In-memory backend for standalone demo mode             |

Browser builds target Chromium 126, Firefox 133, Safari 18.4, and iOS WebKit 18.4. API calls are
queued with 15-second SDK and 45-second HTTP deadlines; only HTTP 401 `oauth_expired` renews the
token and retries once.

```sh
npm run dev -w activity
npm run dev:demo -w activity
npm run build -w activity
npm run check:markup -w activity
```

## Go Activity origin (`activity/server/`)

The Go server listens on `PORT`, requires a 64-character hexadecimal `DISCORD_ACTIVITY_PUBLIC_KEY`,
and exposes unauthenticated `GET /healthz` and `HEAD /healthz` returning `204`. Stage and verify the
origin from the repository root:

```sh
npm ci
.venv/bin/botge-dev activity stage
.venv/bin/botge-dev activity check
```

## Discord URL mappings & HTTPS endpoint

Map these prefixes (without `https://`) in the Discord Developer Portal:

| Prefix       | Target hostname                 |
| ------------ | ------------------------------- |
| `/`          | Cloud Run Go origin hostname    |
| `/botge-api` | Bot's public HTTPS API hostname |
| `/7tv-api`   | `7tv.io`                        |
| `/7tv-cdn`   | `cdn.7tv.app`                   |

To expose `127.0.0.1:3080` from a VM using Tailscale Funnel:

```sh
tailscale funnel --bg http://127.0.0.1:3080
tailscale funnel status
```

Cloudflare Tunnel or a public TLS reverse proxy forwarding to `127.0.0.1:3080` with WebSocket
upgrades and Discord signature headers intact works equivalently.
