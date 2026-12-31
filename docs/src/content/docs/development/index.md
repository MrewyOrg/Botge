---
title: Architecture & Development
description: System architecture, crate boundaries, request flow, and production topology.
sidebar:
  order: 1
---

The production image builds one Rust binary (`crates/botge`). Discord commands, the Activity API,
and the app `/app/v1` API share the same emote catalog and `redb` store. The Discord Activity uses
TypeScript in the browser and Go at the origin; the iPhone and Mac app uses SwiftUI (`BotgeKit`),
the Android app uses Kotlin with Jetpack Compose, and the Windows app uses C# with WinUI 3.

## Rust workspace boundaries

```mermaid
flowchart TB
  bot["botge (binary, wiring, :3081 health)"]

  subgraph adapters["Adapters"]
    direction LR
    discord["botge-discord"]
    commandAdapter["botge-commands"]
    activity["botge-activity"]
    voice["botge-voice"]
  end

  app["botge-app (auth, state, quotes, stacks, Guess)"]

  subgraph services["Services"]
    direction LR
    storage[("botge-storage (redb)")]
    emotes["botge-emotes (7TV + FFmpeg)"]
  end

  quantum["botge-quantum (Q# client)"]
  chemistry["botge-chemistry (RDKit client)"]
  analysis["botge-analysis (Path integral client)"]
  robotics["botge-robotics (MuJoCo compose client)"]
  orbital["botge-orbital (Three-body LogH client)"]
  domain["botge-domain (records, IDs, rules)"]
  control["botge-control (standalone VM control plane)"]
  clientCore["botge-client-core (verified /app/v1, OAuth, Guess & sync core)"]
  clientWasm["botge-client-wasm (wasm-bindgen for Activity & Extension)"]
  clientUniffi["botge-client-uniffi (UniFFI for Swift, Kotlin & C#)"]
  tui["botge-tui (standalone terminal client)"]

  bot -. wires .-> adapters
  discord -->|GuildAccess| app
  commandAdapter -->|slash and prefix| app
  commandAdapter -->|/quantum-emote| quantum
  commandAdapter -->|/react-emote| chemistry
  commandAdapter -->|/path-emote, /gauge-emote mosaic| analysis
  commandAdapter -->|/robot-emote| robotics
  commandAdapter -->|/orbit-emote| orbital
  activity --> app
  voice -->|VoiceSettingsSource| app
  app --> storage
  app --> emotes
  storage --> domain
  emotes --> domain
  quantum --> domain
  chemistry --> domain
  analysis --> domain
  robotics --> domain
  orbital --> domain
  clientWasm --> clientCore
  clientUniffi --> clientCore
  tui --> clientCore
```

Adapters never open `redb`, `botge-emotes` never reads storage, and Discord and Activity stay
independent. `crates/botge/tests/architecture.rs` enforces these edges.

## Request and data flow

```mermaid
flowchart TB
  subgraph commands["Discord commands: /emote-compose or +emote"]
    direction LR
    user(["User"]) --> gateway["Discord gateway"] --> discord["botge-discord"]
    discord --> commandCrate["botge-commands"]
    commandCrate --> compose["botge-app"]
    saved[("botge-storage")] --> compose
    snapshots["botge-emotes snapshots"] --> compose
    compose --> render["botge-emotes FFmpeg"] --> reply(["Attachment reply"])
  end

  subgraph settings["Activity settings: voice example"]
    direction LR
    browser(["Activity"]) -->|"/botge-api"| ingress["HTTPS to :3080"]
    ingress --> api["botge-activity"]
    api --> auth["botge-app"]
    auth <-->|GuildAccess| access["botge-discord"]
    auth -->|allowed| commit[("botge-storage")]
    commit -->|notify after commit| reconcile["botge-voice"]
  end
```

## Production topology

```mermaid
flowchart TB
  discordApp(["Discord client"]) --> proxy["Discord Activity proxy"]
  apps(["iOS, Mac, Android & Windows"]) -->|"/app/v1 bearer"| funnel["Tailscale Funnel / HTTPS"]
  proxy -->|"/"| cloudRun["Cloud Run (Go Activity origin)"]
  proxy -->|"/botge-api"| funnel
  proxy -->|"/7tv-api, /7tv-cdn"| seventv["7TV API & CDN"]
  funnel --> botge["botge container (read-only + /tmp tmpfs)"]
  botge --> nginx["nginx 7TV media cache"]
  botge -.->|"/quantum-emote"| quantum["quantum sidecar :3090"]
  botge -.->|"/react-emote"| chemistry["chemistry sidecar :3091"]
  botge -.->|"/path-emote, /gauge-emote"| analysis["analysis sidecar :3092"]
  botge -.->|"/robot-emote"| robotics["robotics sidecar :3093"]
  botge -.->|"/orbit-emote"| orbital["orbital sidecar :3094"]
  nginx --> seventv
  botge -->|catalog & events| seventv
```

The private health listener on `:3081` exposes `/healthz`, `/readyz`, and `/metrics`. The binary
also supports `--healthcheck` (local readiness probe) and `--verify-database` (offline `redb`
verification).

## Developer guides

- [Rust Workspace](/Botge/development/rust-workspace/)
- [Activity (TypeScript & Go)](/Botge/development/activity/)
- [iOS & macOS Apps (SwiftUI & BotgeKit)](/Botge/development/ios/)
- [Android App (Kotlin & Compose)](/Botge/development/android/)
- [Windows App (WinUI 3)](/Botge/development/windows/)
- [Terminal App (`botge-tui`)](/Botge/development/tui/)
- [Testing & Tooling (`botge-dev`)](/Botge/development/testing-and-tooling/)
- [CI & Releases](/Botge/development/ci-and-releases/)
- [Project History](/Botge/development/history/)
