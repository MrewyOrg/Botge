---
title: Terminal App (botge-tui)
description: Browse 7TV, manage guild emotes, and edit Botge settings from your terminal.
sidebar:
  order: 9
---

`botge-tui` is a Rust terminal client (`crates/botge-tui`, built with `ratatui` and `crossterm`)
that connects to a single self-hosted Botge deployment over `/app/v1` when `BOTGE_APP_API=true`.

Unlike the Discord Activity and mobile/desktop GUI apps, `botge-tui` intentionally omits the
multiplayer **Guess** game and the **`/emote-compose`** multi-layer builder.

## Installing

Pull the prebuilt binaries from the single GHCR OCI package (`ghcr.io/mrewyorg/botge-tui`, tagged
`latest`, `X.Y.Z`, and `sha-<12>`):

| Platform      | Artifact                       |
| ------------- | ------------------------------ |
| Linux AMD64   | `botge-tui-linux-amd64` (musl) |
| Linux ARM64   | `botge-tui-linux-arm64` (musl) |
| macOS ARM64   | `botge-tui-macos-arm64`        |
| Windows AMD64 | `botge-tui-windows-amd64.exe`  |

Pull with `oras`, then verify checksums and GitHub build provenance before running:

```sh
oras pull ghcr.io/mrewyorg/botge-tui:latest
sha256sum -c botge-tui-SHA256SUMS --ignore-missing
gh attestation verify ./botge-tui-linux-amd64 --repo MrewyOrg/Botge
chmod +x ./botge-tui-linux-amd64
```

You can also build directly from source with Rust (`cargo build --release -p botge-tui`).

## Configuration

Store your Botge server URL and Discord Public Client application ID in `config.toml`:

```sh
botge-tui config init \
  --api-base-url https://botge.example.com \
  --discord-app-id 123456789012345678
botge-tui config show
botge-tui config set graphics kitty
botge-tui config set animations false
```

Flags and environment variables (`BOTGE_TUI_CONFIG`, `BOTGE_TUI_API_URL`,
`BOTGE_TUI_DISCORD_APP_ID`, `BOTGE_TUI_REDIRECT_PORT`, `BOTGE_TUI_GRAPHICS`,
`BOTGE_TUI_NO_ANIMATION`, `BOTGE_TUI_GUILD`, `BOTGE_TUI_TOKEN`) override values in `config.toml`.
Tokens are never written into `config.toml`.

## Sign-in and token storage

Run `botge-tui login` (or press `Enter` on the sign-in screen) to open Discord `OAuth2` PKCE in your
browser using a loopback callback listener (`http://127.0.0.1:<port>/callback`). Over SSH or
headless Linux hosts, use `--headless` (or press `h`) to print the URL and paste the redirected
callback URL back into the terminal.

- **Default storage**: OS keyring (`keyring`: Apple Keychain, Windows Credential Manager, or Linux
  Secret Service via pure-Rust `async-secret-service`).
- **Headless fallback**: If the OS keyring is unavailable, tokens fall back automatically to a
  `0600` file (`tokens.json`) inside the config directory.
- **Ephemeral override**: Pass `--token` or `BOTGE_TUI_TOKEN` to authenticate for a single session
  without persisting credentials.
- **Sign out**: Run `botge-tui logout` (or press `o` in Preferences) to revoke best-effort and clear
  stored tokens.

## Emote previews

`botge-tui` decodes static and animated PNG, GIF, and WebP emotes locally (bounded to 8 MiB and 1024
px) and picks a terminal graphics protocol automatically:

- **Kitty** (`auto` detects Kitty, Ghostty, and WezTerm)
- **Sixel** (`auto` detects Windows Terminal, foot, mlterm, yaft, and iTerm2)
- **Half-blocks** (`▀` 24-bit truecolor cells; works in nearly every modern terminal)
- **None** (metadata only)

Cycle the protocol or toggle animations anytime in the Preferences modal (`p`).

## Keyboard shortcuts

| Key         | Action                                         |
| ----------- | ---------------------------------------------- |
| `1` – `4`   | Switch tabs (Server, Added, Trending, Top)     |
| `j` / `k`   | Move cursor down / up (also arrow keys)        |
| `/` / `t`   | Search by name / filter by comma-separated tag |
| `m` / `o`   | Cycle motion / overlay filter                  |
| `[` / `]`   | Previous / next 7TV discovery page             |
| `a` / `d`   | Add / remove highlighted emote                 |
| `Space`     | Toggle emote in batch selection (max 12)       |
| `A` / `D`   | Batch add / remove selected emotes             |
| `s` / `h`   | Open Settings / Catalog History (admin only)   |
| `g` / `p`   | Open Server Switcher / Preferences modal       |
| `r`         | Refresh active tab or revision history         |
| `?` / `Esc` | Help overlay / return to Catalog or cancel     |
| `q`         | Quit (prompts if Settings has unsaved edits)   |

In **Settings**, press `b` to edit your personal border hex color (`x` clears it). Administrators
can also press `v` (voice channel), `e` (status toggle), `i` (status emoji), `u` (7TV set ID), and
`a` (allow everyone). Press `w` to save changes.

In **History**, highlight a revision, press `Enter` (or `p`) to preview the restore diff, and press
`R` to confirm and restore.
