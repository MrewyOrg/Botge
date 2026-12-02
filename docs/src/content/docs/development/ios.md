---
title: iOS App (SwiftUI & BotgeKit)
description: XcodeGen setup, Discord PKCE login, free Apple ID signing, checks, and Lockdown Mode.
sidebar:
  order: 4
---

The iOS app targets iOS 27+ and talks to a single Botge deployment over `/app/v1` when
`BOTGE_APP_API=true`.

## Layout

| Path                 | Contents                                                |
| -------------------- | ------------------------------------------------------- |
| `project.yml`        | XcodeGen specification (`Botge.xcodeproj` is generated) |
| `Config/`            | Shared build settings and `Botge.local.xcconfig`        |
| `Botge/`             | App target: screens, app model, assets, `Info.plist`    |
| `BotgeKit/`          | Framework: Discord PKCE login, API client, preferences  |
| `BotgeLiveActivity/` | Widget extension for the Guess Live Activity            |
| `BotgeKitTests/`     | Swift Testing unit tests, including `LockdownTests`     |
| `BotgeTests/`        | App unit tests (ViewInspector)                          |
| `BotgeUITests/`      | XCUITest flows against offline fixture data             |
| `TestPlans/`         | Default and Lockdown Mode test plans                    |
| `Tools/`             | Pinned XcodeGen, SwiftFormat, and SwiftLint             |

## First run (Xcode 27)

1. Build pinned tools once: `.venv/bin/botge-dev ios setup`.
2. Copy `ios/Config/Botge.local.example.xcconfig` to `ios/Config/Botge.local.xcconfig` and set
   `DISCORD_APPLICATION_ID`, `BOTGE_API_BASE_URL` (escape `https://` as `https:/$()/` because
   `xcconfig` treats `//` as a comment), `BOTGE_BUNDLE_PREFIX`, and `DEVELOPMENT_TEAM`.
3. Generate the project: `.venv/bin/botge-dev ios generate`.
4. In the Discord Developer Portal under OAuth2, add redirect `discord-<APP_ID>:/authorize/callback`
   and enable **Public Client** (PKCE).
5. Free Apple ID device builds expire after seven days; re-run from Xcode to renew.

## Checks & Lockdown Mode

- `.venv/bin/botge-dev ios format` / `lint` / `analyze`
- `.venv/bin/botge-dev ios test` (90% per-file line, region, and function coverage)
- `.venv/bin/botge-dev ios lockdown` (runs Lockdown Mode test plan)
- `.venv/bin/botge-dev ios targeted <Suite>` / `run --fixtures` / `ci`

The app avoids everything Lockdown Mode restricts: it has no web views, renders legal documents
natively, and loads animated 7TV emotes as GIF (and still ones as PNG) because ImageIO decodes WebP
roughly 20x slower in Lockdown Mode.
