---
title: iOS & macOS Apps (SwiftUI & BotgeKit)
description:
  XcodeGen setup, Discord PKCE login, free Apple ID signing, checks, Lockdown Mode, and the native
  macOS app.
sidebar:
  order: 4
---

The iOS app targets iOS 27+ and the native macOS app macOS 27+; both talk to a single Botge
deployment over `/app/v1` when `BOTGE_APP_API=true`.

## Layout

| Path                 | Contents                                                                |
| -------------------- | ----------------------------------------------------------------------- |
| `project.yml`        | XcodeGen specification (`Botge.xcodeproj` is generated)                 |
| `Config/`            | Shared build settings and `Botge.local.xcconfig`                        |
| `Botge/`             | App target: screens, app model, assets, `Info.plist`                    |
| `BotgeKit/`          | Framework: Discord PKCE login, API client, preferences                  |
| `BotgeClientFFI/`    | Local Swift package wrapping gitignored UniFFI bindings and XCFramework |
| `BotgeLiveActivity/` | Widget extension for the Guess Live Activity                            |
| `BotgeMac/`          | macOS-only files: sidebar window, menu commands                         |
| `BotgeKitTests/`     | Swift Testing unit tests, including `LockdownTests`                     |
| `BotgeTests/`        | App unit tests (ViewInspector)                                          |
| `BotgeUITests/`      | XCUITest flows against offline fixture data                             |
| `BotgeMacTests/`     | macOS window tests that draw each screen with fixtures                  |
| `BotgeMacUITests/`   | XCUITest flows for the Mac window, menus, lock, login                   |
| `TestPlans/`         | Default, Lockdown Mode and macOS test plans                             |
| `Tools/`             | Pinned XcodeGen, SwiftFormat, and SwiftLint                             |

## First run (Xcode 27)

1. Build pinned tools once: `.venv/bin/botge-dev ios setup`.
2. Copy `ios/Config/Botge.local.example.xcconfig` to `ios/Config/Botge.local.xcconfig` and set
   `DISCORD_APPLICATION_ID`, `BOTGE_API_BASE_URL` (escape `https://` as `https:/$()/` because
   `xcconfig` treats `//` as a comment), `BOTGE_BUNDLE_PREFIX`, and `DEVELOPMENT_TEAM`.
3. Generate the project: `.venv/bin/botge-dev ios generate`.
4. In the Discord Developer Portal under OAuth2, add redirect `discord-<APP_ID>:/authorize/callback`
   and enable **Public Client** (PKCE). Keep `https://127.0.0.1` first in the redirect list, or the
   Activity cannot authorize (see
   [redirect order](/Botge/development/activity/#discord-oauth2-redirects)).
5. Free Apple ID device builds expire after seven days; re-run from Xcode to renew.

## Checks & Lockdown Mode

- `.venv/bin/botge-dev ios format` / `lint` / `analyze` / `static` (SwiftFormat, SwiftLint, and
  Swift doc tag checks)
- `.venv/bin/botge-dev ios test` (90% per-file line, region, and function coverage)
- `.venv/bin/botge-dev ios lockdown` (runs `Lockdown.xctestplan` with `BotgeKitTests`,
  `LockdownModeUITests`, and `EmotesUITests`; CI runs `--without-building`)
- `.venv/bin/botge-dev ios targeted <Suite>` / `run --fixtures` / `ci`

The app avoids everything Lockdown Mode restricts: it has no web views, renders legal documents
natively, and loads animated 7TV emotes as GIF (and still ones as PNG) because ImageIO decodes WebP
roughly 20x slower in Lockdown Mode.

## macOS app

The `BotgeMac` target (scheme **Botge macOS**) compiles the same `Botge/` sources natively for the
Mac, not through Mac Catalyst. `BotgeKit` builds for both platforms. Files in `BotgeMac/` replace
the iOS tab bar with a sidebar window (Emotes, Guess, Server; Settings opens with ⌘,) and add menu
commands: ⌘1–⌘3 switch sections, ⌘F finds emotes, ⌘R refreshes, ⇧⌘C copies the previewed or selected
emote's name, and the Emotes menu switches servers. The Mac has no Live Activities, so the Live
Activity code is iOS-only. App Lock asks for Touch ID or the login password.

- `.venv/bin/botge-dev ios mac-run [--fixtures]` builds and opens the app, or press ⌘R on the
  **Botge macOS** scheme in Xcode.
- `.venv/bin/botge-dev ios mac-test [Target/Suite]` runs `BotgeKitMacTests` (BotgeKitTests compiled
  for macOS), `BotgeMacTests` and `BotgeMacUITests`; pass `BotgeMacUITests` to run only the UI
  flows. The window tests attach a snapshot of each screen to the result bundle
  (`xcrun xcresulttool export attachments`).
- The app is sandboxed with outgoing connections and the data protection Keychain. Its Keychain
  group needs a provisioning profile, so builds and tests sign with `DEVELOPMENT_TEAM` and
  `-allowProvisioningUpdates`; Xcode registers the Mac with the team on first use. CI has no team
  and runs `botge-dev ios mac-build --unsigned` instead of the tests.
- Login uses the same `discord-<APP_ID>:/authorize/callback` redirect and needs no Developer Portal
  change.
- `BotgeMacUITests` launch the app with `BOTGE_UI_TEST=1` and debug-only stand-ins:
  `BOTGE_UI_TEST_SIGNED_OUT=1`, `BOTGE_UI_TEST_LOGIN=approve|cancel` (replaces the Discord sheet;
  the fixture transport accepts only its code), `BOTGE_UI_TEST_APP_LOCK=1` and
  `BOTGE_UI_TEST_UNLOCK=approve|refuse|refuse-once` (replaces Touch ID). The first run asks for an
  administrator password or Touch ID to turn on macOS Automation Mode; `automationmodetool` shows
  its state. The copy test replaces the clipboard.
- `ScreenshotTourUITests` walk every Mac screen in light and dark mode at 720x480 and 1440x900
  (`BOTGE_UI_TEST_WINDOW`) and attach a screenshot of each to the result bundle.
