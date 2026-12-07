<h1 align="center">
  <img src="assets/botge-icon.png" alt="Botge logo" width="96" height="96"><br>
  Botge
</h1>

<p align="center">
  7TV emotes for Discord: chat, an Activity, and iPhone, Mac, Android and Windows apps.
</p>

<p align="center">
  <a
    href="https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml"
    ><img
      src="https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev"
      alt="CI"
  /></a>
  <a
    href="https://github.com/MrewyOrg/Botge/actions/workflows/docs.yml"
    ><img
      src="https://github.com/MrewyOrg/Botge/actions/workflows/docs.yml/badge.svg?branch=main"
      alt="Docs"
  /></a>
  <a
    href="https://github.com/MrewyOrg/Botge/actions/workflows/codeql.yml?query=branch%3Amain+event%3Apush"
    ><img
      src="https://github.com/MrewyOrg/Botge/actions/workflows/codeql.yml/badge.svg?branch=main&amp;event=push"
      alt="CodeQL"
  /></a>
  <a
    href="https://github.com/MrewyOrg/Botge/releases/latest"
    ><img
      src="https://img.shields.io/github/v/release/MrewyOrg/Botge"
      alt="Latest release"
  /></a>
  <a
    href="LICENSE.txt"
    ><img
      src="https://img.shields.io/github/license/MrewyOrg/Botge"
      alt="License"
  /></a>
</p>

<p align="center">
  <a
    href="crates/"
    ><img
      src="https://img.shields.io/badge/Rust-000000?logo=rust&amp;logoColor=white"
      alt="Rust"
  /></a>
  <a
    href="activity/"
    ><img
      src="https://img.shields.io/badge/TypeScript-3178C6?logo=typescript&amp;logoColor=white"
      alt="TypeScript"
  /></a>
  <a
    href="activity/server/"
    ><img
      src="https://img.shields.io/badge/Go-00ADD8?logo=go&amp;logoColor=white"
      alt="Go"
  /></a>
  <a
    href="ios/"
    ><img
      src="https://img.shields.io/badge/Swift-F05138?logo=swift&amp;logoColor=white"
      alt="Swift"
  /></a>
  <a
    href="android/"
    ><img
      src="https://img.shields.io/badge/Kotlin-7F52FF?logo=kotlin&amp;logoColor=white"
      alt="Kotlin"
  /></a>
  <a
    href="windows/"
    ><img
      src="https://img.shields.io/badge/C%23-239120?logo=csharp&amp;logoColor=white"
      alt="C#"
  /></a>
  <a
    href="quantum/"
    ><img
      src="https://img.shields.io/badge/Q%23-5C2D91"
      alt="Q#"
  /></a>
</p>

Botge brings 7TV emotes to Discord. Send and stack them in chat, browse and compose them in a
Discord Activity, play a multiplayer guessing game, and manage each server's catalog from the web or
from native iPhone, Mac, Android and Windows apps. Everything is open source and self-hostable.

## What's in Botge

- :robot: **Discord bot** (Rust): stack emotes and images with `/emote-compose` or `+emote`, save
  and repost 7TV compositions with `/emote-stack`, save message text and post it later with
  `/quote`, and use server tools such as voice status, `/emote-shortcuts` and `/clear-messages`.
- :art: **Discord Activity** (TypeScript, served by a signed Go origin): browse, compose and manage
  each server's emotes with catalog history, and play multiplayer emote guessing (Guess).
- :iphone: **iPhone & Mac app** (SwiftUI, iOS 27+ and macOS 27+): manage server catalogs, browse 7TV
  and play Guess, with a Lock Screen Live Activity on iPhone.
- :green_heart: **Android app** (Kotlin and Jetpack Compose, Android 9+): the same app for Android,
  with a Guess match notification.
- :desktop_computer: **Windows app** (C# and WinUI 3, Windows 11): the same app for Windows, with a
  Guess notification and App Lock.
- :atom_symbol: **Quantum and chemistry emotes**: `/quantum-emote` draws a pair from a simulated Q#
  circuit and `/react-emote` reacts two emotes in an RDKit sidecar. Both sidecars are optional and
  come with a specification and proofs.
- :books: **Documentation site**: a Starlight site with user, hosting, development and API docs.
- :gear: **`botge-control`**: a host tool for provisioning, rollbacks, backups and self-update.

The iPhone, Mac, Android and Windows apps talk to the bot through the same bearer-only `/app/v1`
API, which a self-hosted instance enables with `BOTGE_APP_API=true`.

## Run your own Botge

You need Docker with Compose v2 and a Discord application with a bot token. Enable the **Server
Members Intent** in the application's Bot settings.

```sh
cp .env.example .env # set APP_ID and DISCORD_TOKEN
cp botge.example.config.jsonc botge.config.json
docker compose up -d # nginx and the bot
docker compose exec botge /app/botge --healthcheck
```

Add optional overlays by combining Compose files, for example
`docker compose -f compose.yaml -f compose.activity.yaml up -d`. The overlays are
`compose.activity.yaml`, `compose.quantum.yaml`, `compose.chemistry.yaml` and `compose.build.yaml`
(build images locally). The
[Quick Start](https://mrewyorg.github.io/Botge/getting-started/quick-start/) covers each step, and
[Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/) covers production VMs,
`botge-control` and backups.

## Develop

On a Mac, `brew bundle` installs the system tools from the [`Brewfile`](Brewfile); on Windows,
`winget import -i winget.json` installs the Windows developer tools. Then install the pinned Node
and Python environments and check what is still missing:

```sh
fnm install && npm ci
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev doctor # add --go, --proofs, --android or --windows as needed
```

Each component has its own quick commands:

| Area             | Commands                                                                 |
| ---------------- | ------------------------------------------------------------------------ |
| Rust bot         | `cargo check --workspace`, `.venv/bin/botge-dev rust static`             |
| Activity         | `npm run dev -w activity`, `npm run check:markup -w activity`            |
| iPhone & Mac app | `.venv/bin/botge-dev ios setup`, `.venv/bin/botge-dev ios test`          |
| Android app      | `.venv/bin/botge-dev android static`, `.venv/bin/botge-dev android test` |
| Windows app      | `.venv/bin/botge-dev windows static`, `.venv/bin/botge-dev windows test` |
| Docs site        | `.venv/bin/botge-dev docs check`                                         |
| TypeScript       | `npm run check`                                                          |
| Proofs           | `.venv/bin/botge-dev proofs core`, `.venv/bin/botge-dev proofs quantum`  |

Every stack is held to strict linters, dependency security auditing and a coverage gate in CI. The
[Testing & Tooling](https://mrewyorg.github.io/Botge/development/testing-and-tooling/) guide lists
every check and its prerequisites.

## Documentation

The [Botge documentation site](https://mrewyorg.github.io/Botge/) is the single source of truth for
user, hosting, development and API docs:

- [Getting Started](https://mrewyorg.github.io/Botge/getting-started/): what Botge does and where to
  begin
- [User Guide](https://mrewyorg.github.io/Botge/user-guide/): chat commands, the Activity, Guess and
  the apps
- [Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/): configuration, `botge-control`,
  production contracts, backups and resource limits
- [Architecture & Development](https://mrewyorg.github.io/Botge/development/): crate boundaries, the
  Activity, the apps, testing and CI/release workflows
- [Science](https://mrewyorg.github.io/Botge/science/): the Q# circuit and RDKit reactions, with
  their proofs
- [API Reference](https://mrewyorg.github.io/Botge/api/): generated Rust (`cargo doc`) and Activity
  (`TypeDoc`) docs
- Legal: [Terms of Service](https://mrewyorg.github.io/Botge/legal/terms/) and
  [Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/), the iPhone and Mac
  [App Terms](https://mrewyorg.github.io/Botge/legal/app-terms/) and
  [App Privacy Policy](https://mrewyorg.github.io/Botge/legal/app-privacy/), the Android
  [Terms](https://mrewyorg.github.io/Botge/legal/android-terms/) and
  [Privacy Policy](https://mrewyorg.github.io/Botge/legal/android-privacy/), and the Windows
  [Terms](https://mrewyorg.github.io/Botge/legal/windows-terms/) and
  [Privacy Policy](https://mrewyorg.github.io/Botge/legal/windows-privacy/)

## Repository layout

| Path                       | What it holds                                              |
| -------------------------- | ---------------------------------------------------------- |
| [`crates/`](crates/)       | Rust workspace: bot, adapters, core logic, `botge-control` |
| [`activity/`](activity/)   | TypeScript Discord Activity and its signed Go origin       |
| [`ios/`](ios/)             | SwiftUI iPhone and Mac app, `BotgeKit`, Live Activity      |
| [`android/`](android/)     | Kotlin and Jetpack Compose Android app                     |
| [`windows/`](windows/)     | WinUI 3 Windows 11 app and `Botge.Core`                    |
| [`docs/`](docs/)           | Starlight documentation site and legal source files        |
| [`quantum/`](quantum/)     | Q# circuit, FastAPI sidecar, specification and proofs      |
| [`chemistry/`](chemistry/) | RDKit sidecar, 2D diagrams, specification and proofs       |
| [`proofs/`](proofs/)       | Lean 4 proofs of the core emote stack and catalog rules    |
| [`scripts/`](scripts/)     | Python helpers, including the `botge-dev` CLI              |
| [`tests/`](tests/)         | Cross-language tests and coverage gates                    |
| [`nginx/`](nginx/)         | Reverse proxy configuration for the Compose stack          |

## Contributing

Branch from `dev`, open a pull request into `dev`, and merge once the `CI` check passes. Nobody
pushes to `dev` or `main` directly, and releases reach `main` through a release pull request from
`dev`. Read [CONTRIBUTING.md](.github/CONTRIBUTING.md) and the
[Architecture & Development](https://mrewyorg.github.io/Botge/development/) docs before your first
change. Ask questions in [discussions](https://github.com/MrewyOrg/Botge/discussions), report bugs
in [issues](https://github.com/MrewyOrg/Botge/issues), and see [SECURITY.md](.github/SECURITY.md)
for vulnerabilities.

## Project information

The [cost policy](https://mrewyorg.github.io/Botge/hosting/production-contracts/#cost-policy)
requires new tooling and infrastructure to remain free to use. See
[releases](https://github.com/MrewyOrg/Botge/releases) for changes.

Botge is licensed under the [MIT License](LICENSE.txt).
