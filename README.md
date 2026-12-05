<h1 align="center">
  <img src="assets/botge-icon.png" alt="Botge logo" width="96" height="96"><br>
  Botge
</h1>

<p align="center">7TV emotes for Discord: chat, an Activity, and iPhone, Mac and Android apps.</p>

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
    href="quantum/"
    ><img
      src="https://img.shields.io/badge/Q%23-5C2D91"
      alt="Q#"
  /></a>
</p>

Botge brings 7TV emotes to Discord: send and stack them in chat, browse and compose them in a
Discord Activity, play a guessing game, and manage each server's catalog from the web or the iPhone,
Mac and Android apps.

## Features

| Feature                          | What it does                                              |
| -------------------------------- | --------------------------------------------------------- |
| :speech_balloon: **Chat emotes** | Stack emotes and images with `/emote-compose` or `+emote` |
| :art: **Discord Activity**       | Browse, compose and manage emotes, with catalog history   |
| :dart: **Guess**                 | Multiplayer emote guessing in the Activity and the apps   |
| :iphone: **iPhone & Mac app**    | Native SwiftUI app; Lock Screen Live Activity on iPhone   |
| :robot: **Android app**          | Native Compose app with a Guess match notification        |
| :atom_symbol: **Quantum emotes** | `/quantum-emote` draws a pair from a simulated Q# circuit |
| :test_tube: **Chemistry emotes** | `/react-emote` reacts two emotes in an RDKit sidecar      |
| :wrench: **Server tools**        | Voice status, `/emote-shortcuts` and `/clear-messages`    |
| :memo: **Personal quotes**       | Save message text and post it later with `/quote`         |
| :package: **Saved emote stacks** | Save and repost 7TV compositions with `/emote-stack`      |

## Documentation

The [Botge documentation site](https://mrewyorg.github.io/Botge/) is the single source of truth for
user, hosting, development, and API docs:

- [Getting Started](https://mrewyorg.github.io/Botge/getting-started/) — quick local Compose setup
- [User Guide](https://mrewyorg.github.io/Botge/user-guide/) — chat commands, Activity, Guess, apps
- [Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/) — `.env`, `botge-control`,
  production contracts, backups, and resource limits
- [Architecture & Development](https://mrewyorg.github.io/Botge/development/) — crate boundaries,
  testing (`botge-dev`), and CI/release workflows
- [Science](https://mrewyorg.github.io/Botge/science/) — Q# circuit and RDKit reaction proofs
- [API Reference](https://mrewyorg.github.io/Botge/api/) — generated Rust (`cargo doc`) and Activity
  (`TypeDoc`) docs
- [Terms of Service](https://mrewyorg.github.io/Botge/legal/terms/) &
  [Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/), plus the apps'
  [App Terms](https://mrewyorg.github.io/Botge/legal/app-terms/) &
  [App Privacy Policy](https://mrewyorg.github.io/Botge/legal/app-privacy/) (Android:
  [Terms](https://mrewyorg.github.io/Botge/legal/android-terms/),
  [Privacy](https://mrewyorg.github.io/Botge/legal/android-privacy/))

## Repository

| Path                       | What it holds                                           |
| -------------------------- | ------------------------------------------------------- |
| [`crates/`](crates/)       | Rust bot: commands, voice, storage and the Activity API |
| [`activity/`](activity/)   | TypeScript Discord Activity and its signed Go origin    |
| [`ios/`](ios/)             | SwiftUI iPhone and Mac app, `BotgeKit`, Live Activity   |
| [`android/`](android/)     | Kotlin and Jetpack Compose Android app                  |
| [`quantum/`](quantum/)     | Q# circuit, FastAPI sidecar, specification and proofs   |
| [`chemistry/`](chemistry/) | RDKit sidecar, 2D diagrams, spec and proofs             |
| [`docs/`](docs/)           | Starlight documentation site and legal source files     |
| [`scripts/`](scripts/)     | Python and shell helpers (`botge-dev`)                  |
| [`tests/`](tests/)         | Cross-language tests and coverage gates                 |

## Contributing

Start with the [Architecture & Development](https://mrewyorg.github.io/Botge/development/) docs and
[CONTRIBUTING.md](.github/CONTRIBUTING.md). Ask questions in
[discussions](https://github.com/MrewyOrg/Botge/discussions) and report bugs in
[issues](https://github.com/MrewyOrg/Botge/issues).

## Project information

The [cost policy](https://mrewyorg.github.io/Botge/hosting/production-contracts/#cost-policy)
requires new tooling and infrastructure to remain free to use. See
[releases](https://github.com/MrewyOrg/Botge/releases) for changes.

Botge is licensed under the [MIT License](LICENSE.txt).
