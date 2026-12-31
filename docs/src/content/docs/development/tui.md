---
title: Terminal App (botge-tui)
description: Crate layout, event loop architecture, graphics encoders, tests, and release builds.
sidebar:
  order: 10
---

`crates/botge-tui` is a standalone workspace binary crate (not in `default-members`) that talks to
Botge's bearer-only `/app/v1` API and public 7TV GraphQL/CDN endpoints via `botge-client-core`
without depending on `axum`, `serenity`, `songbird`, or `redb`.

`crates/botge/tests/architecture.rs` enforces that isolation. The client intentionally omits the
**Guess** game and **`/emote-compose`** builder.

## Module layout

| File              | Responsibility                                                |
| ----------------- | ------------------------------------------------------------- |
| `src/main.rs`     | Thin entrypoint delegating to `botge_tui::runtime::run_main`  |
| `src/config.rs`   | `clap` CLI flags, env vars, XDG paths, `0600` TOML config     |
| `src/wire.rs`     | `/app/v1` serde contracts, filters, 7TV discovery & CDN URLs  |
| `src/auth.rs`     | Discord `OAuth2` PKCE, loopback listener, keyring/file store  |
| `src/api.rs`      | Bounded `reqwest` clients for `/app/v1` and 7TV v4 GraphQL    |
| `src/watch.rs`    | `/app/v1/catalog/ws` ticket handshake and backoff loop        |
| `src/cache.rs`    | Bounded on-disk JSON snapshot and SHA-256 media cache         |
| `src/media.rs`    | Bounded PNG/GIF/WebP decoder and integer nearest-neighbor     |
| `src/graphics.rs` | Kitty, Sixel, and half-block encoders plus `AnimationClock`   |
| `src/state.rs`    | Pure `AppState` reducer returning typed `Effect` commands     |
| `src/ui.rs`       | `ratatui` layout and rendering for auth, views, and modals    |
| `src/runtime.rs`  | `TerminalDriver`, RAII `CrosstermDriver`, async effect runner |
| `tests/`          | `cli_smoke.rs` exercising the compiled `botge-tui` binary     |

## Architecture and data flow

```mermaid
flowchart LR
  user(["Terminal User"]) --> driver["TerminalDriver (CrosstermDriver)"]
  driver -->|KeyEvent| state["AppState reducer"]
  state -->|Effect list| runtime["runtime.rs async runner"]
  runtime --> api["BotgeClient (/app/v1)"]
  runtime --> seventv["SevenTvClient (7TV v4 + CDN)"]
  runtime --> watch["watch_loop (/app/v1/catalog/ws)"]
  runtime --> cache[("DiskCache")]
  cache --> media["media.rs decode"]
  media --> gfx["graphics.rs encoders"]
  runtime -->|AsyncMsg / WatchUpdate| state
  state --> ui["ui.rs ratatui render"]
  ui --> driver
  gfx --> driver
```

## Security and contracts

- `wire.rs` deserializes every non-game fixture under `tests/fixtures/wire/` and matches
  `tests/fixtures/discovery/seventv-page.json` against `seventv-page.expected.json`.
- `emote_image_url` rewrites `/7tv-cdn/...` to `https://cdn.7tv.app/{stem}.{gif|png}{query}` and
  rejects `..`, backslashes, whitespace, `.avif`, and off-host URLs.
- `api.rs` and `auth.rs` disable HTTP redirects, enforce response-size caps, validate Discord
  snowflakes, and redact token fields with `Zeroizing<String>`.
- `auth.rs` dispatches `keyring`'s `async-secret-service` calls on a dedicated OS thread rather than
  Tokio workers to avoid blocking the runtime.
- `runtime.rs` initializes `tracing_subscriber` to `io::sink()` in interactive mode so logs never
  corrupt terminal rendering.

## Testing and verification

```sh
.venv/bin/botge-dev rust static -p botge-tui
.venv/bin/botge-dev rust stable -p botge-tui
.venv/bin/botge-dev rust miri -p botge-tui
.venv/bin/botge-dev rust coverage -p botge-tui
.venv/bin/botge-dev rust dependencies
```

Headless UI rendering tests use `ratatui::backend::TestBackend`, and event-loop integration tests
pair `MockDriver` with loopback Axum servers and `MemoryTokenStore`. Miri runs pure unit tests in
`config`, `wire` (excluding fixture file reads), `graphics`, and `state`.

## Release packaging

`.github/actions/build-tui/action.yml` builds four release binaries using the workspace's pinned
stable `rust-version`:

- `x86_64-unknown-linux-musl` (`ubuntu-24.04`)
- `aarch64-unknown-linux-musl` (`ubuntu-24.04-arm`)
- `aarch64-apple-darwin` (`macos-15`)
- `x86_64-pc-windows-msvc` (`windows-latest`)

`_release-build.yml` smoke-tests `--version` and uploads each binary as an artifact. After
production approval, `_release-deploy.yml` verifies all four SHA-256 digests, writes
`botge-tui-SHA256SUMS`, generates a provenance bundle (`botge-tui.intoto.jsonl`) with
`actions/attest@v4.2.2`, and publishes all six files as layers in one GHCR OCI package
(`ghcr.io/mrewyorg/botge-tui`, tagged `sha-<12>`, `X.Y.Z`, and `latest`).
