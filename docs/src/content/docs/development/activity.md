---
title: Activity (TypeScript & Go)
description: Browser Activity modules, Go signed origin, and Discord URL mappings.
sidebar:
  order: 3
---

The Discord Activity pairs a TypeScript/SCSS Vite bundle (`activity/src/`) with a signed Go origin
(`activity/server/`) that verifies Discord proxy signatures and embeds the production assets.

## Browser modules (`activity/src/`)

| Module               | Responsibility                                          |
| -------------------- | ------------------------------------------------------- |
| `index.ts`           | Initializes Discord SDK and connects feature modules    |
| `activity-api.ts`    | Queued OAuth session and route request contracts        |
| `features.ts`        | Resolved build flags and guild launch context           |
| `page-navigation.ts` | Catalog, game, and settings navigation                  |
| `catalog/*`          | Parsing, 7TV discovery, tiles, bulk actions, WebSocket  |
| `composer/`          | Layer order, composition limits, previews, border       |
| `settings/`          | Voice, catalog history (32 revisions), 7TV policy       |
| `game/*`             | Ticketed WebSocket rooms, blur reveal, scoreboard       |
| `wasm-core.ts`       | WebAssembly adapter backing validation, sync, and Guess |
| `demo/`              | In-memory backend for standalone demo mode              |

Browser builds target Chromium 126, Firefox 133, Safari 18.4, and iOS WebKit 18.4. Run
`.venv/bin/botge-dev client build-wasm` to emit the gitignored `crates/botge-client-wasm/pkg/`
bindings before local TypeScript or Vite runs (`botge-dev activity stage` generates them
automatically if absent). API calls are queued with 15-second SDK and 45-second HTTP deadlines; only
HTTP 401 `oauth_expired` renews the token and retries once.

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

## Discord OAuth2 redirects

The Activity calls `authorize` without a `redirect_uri`, so Discord uses the **first** redirect
registered under **OAuth2 -> Redirects**. Register `https://127.0.0.1` and keep it first. When a
native app's `discord-<APP_ID>:/authorize/callback` comes first, Discord shows the consent dialog
but **Authorize** does nothing: no request reaches `/botge-api/auth`, and every Activity panel shows
its generic "Could not load …" message. The portal keeps redirects in the order they were added, so
to fix the order, remove the other redirects and add them again after `https://127.0.0.1`.

Native apps share this application (the bot accepts only tokens issued to `APP_ID`), so the full
list is:

1. `https://127.0.0.1` (Activity; must be first)
2. `discord-<APP_ID>:/authorize/callback` (iPhone, Mac, Android and packaged Windows apps)
3. `http://127.0.0.1:<port>/callback` (Windows builds with a pinned or loopback `redirectPort`)

Keep **Public Client** enabled: the native apps exchange codes with PKCE and no client secret.
