---
title: Android App (Kotlin & Compose)
description:
  Gradle setup, Discord PKCE login, emotes and 7TV discovery, checks, screenshots, and Advanced
  Protection.
sidebar:
  order: 5
---

The Android app targets Android 9 (API 28) and later, is built for Android 17 (API 37), and talks to
a single Botge deployment over `/app/v1` when `BOTGE_APP_API=true`. It is native Kotlin with Jetpack
Compose and Material 3, and uses the wallpaper's colors on Android 12 and later.

## Layout

| Path                         | Contents                                                      |
| ---------------------------- | ------------------------------------------------------------- |
| `core/`                      | JVM library: configuration, login, API and 7TV clients        |
| `ffi/`                       | Gitignored UniFFI Kotlin/JNA bindings (`client build-uniffi`) |
| `app/`                       | Android app: screens, Keystore token storage, Auth Tab login  |
| `app/src/test/`              | Robolectric flow, unit, and screenshot tests                  |
| `app/src/test/screenshots/`  | Reviewed golden images: phone and tablet, light and dark      |
| `app/src/androidTest/`       | Emulator tests: Keystore, Advanced Protection, launch         |
| `gradle/libs.versions.toml`  | Every dependency and plugin version                           |
| `*.lockfile`                 | Locked dependency versions, refreshed by `android lock`       |
| `config/detekt/`, `lint.xml` | detekt and Android Lint settings                              |

## First run

1. Install JDK 21 and the Android SDK, and set `ANDROID_HOME` or `android/local.properties`. Gradle
   finds JDKs installed system-wide, so `./gradlew` (`gradlew.bat` on Windows) and the VS Code
   Kotlin extension need one even when Android Studio is installed: its bundled runtime is only used
   inside Android Studio. Install Temurin 21 with `brew install --cask temurin@21` on macOS,
   `winget install EclipseAdoptium.Temurin.21.JDK` on Windows, or `sudo apt install openjdk-21-jdk`
   on Debian/Ubuntu. The build never downloads a JDK itself, so toolchains come only from what you
   install. Run `.venv/bin/botge-dev doctor --android`
   (`.venv\Scripts\botge-dev.exe doctor --android` on Windows) to verify both.
2. Copy `android/botge.local.example.properties` to `android/botge.local.properties` and set
   `botge.apiBaseUrl` and `botge.discordApplicationId`. Debug builds also accept plain HTTP to a
   local address, such as `http://10.0.2.2:8080/app/v1` for the emulator's host computer.
3. In the Discord Developer Portal under OAuth2, the app uses the iPhone app's redirect,
   `discord-<APP_ID>:/authorize/callback`, with **Public Client** (PKCE) enabled. Keep
   `https://127.0.0.1` first in the redirect list, or the Activity cannot authorize (see
   [redirect order](/Botge/development/activity/#discord-oauth2-redirects)).
4. Open `android/` in Android Studio, or run `./gradlew :app:installDebug` with a device attached.

A build without values starts on a screen that names the missing setting. Values are compiled in;
nothing is entered in the app.

## Login and token storage

Login opens Discord in an
[Auth Tab](https://developer.chrome.com/docs/android/custom-tabs/guide-auth-tab) in the user's
browser, with an ephemeral session where the browser supports it, and falls back to the
`discord-<APP_ID>` redirect for browsers without Auth Tabs. The PKCE verifier and `state` survive
Android ending the app while the browser is open. Tokens are encrypted with AES-GCM under a key that
never leaves the Android Keystore (StrongBox where available), kept in `noBackupFilesDir`, and
excluded from backups and device transfers.

## Emotes, discovery and history

After login, a navigation bar (a rail on wider screens) switches between **Emotes**, **Guess**,
**Server** and **Servers**. Picking a server opens its emote catalog.

- **Catalog**: search, filters (animated or static, overlaying or regular, added only, tags), pull
  to refresh, and a preview sheet that opens fully expanded and closes on back or an outside tap.
  Members who can manage emotes add and remove them from the preview, or long-press to select up to
  12 for one batch change. Emotes that fail stay selected so they can be retried.
- **Trending** and **Top**: 7TV's weekly and all-time rankings, requested straight from the device
  to `7tv.io` with NSFW, private and unlisted emotes dropped. The grid keeps loading pages as it
  scrolls, not only the first one, and continues past pages that add nothing new.
- **Catalog history** (server administrators): the server's catalog revisions, a preview of what a
  restore changes, and the restore itself. A restore waits while the server settings have unsaved
  changes, and afterwards both the emotes and the settings load again.

Images load with Coil from 7TV's CDN only. Animated WebP and GIF emotes play through Android's
`ImageDecoder`; when the system's animations are off, only the first frame is shown.

## Server settings

The **Server** tab edits drafts that apply only on **Save**; **Discard** asks first.

- Administrators choose Botge's voice channel and its channel status (up to 128 bytes), the 7TV set
  that feeds the catalog, and who may manage emotes (everyone, or up to 25 roles). Saved channels or
  roles the server no longer lists stay visible so they can be removed.
- Everyone sets their own emote border color, which Botge uses in every server.

## Guess

**Guess** creates a room with a random six-letter code, or joins one by code, through
`/app/v1/game/join` and the room's WebSocket. App rooms are separate from Discord Activity games.

- The emote starts blurred and sharpens over the round. Android 12 and later blur it; older versions
  show it at a few pixels and step up, since they cannot blur. The countdown runs on real time even
  when system animations are off.
- The guess field is limited to the hint's length. Phones keep the keyboard down until the player
  taps the field, as on iPhone, so it does not cover the emote; windows at least 600dp wide focus
  the field when a round starts and after a wrong guess. A wrong guess shakes the field once and the
  status line, which TalkBack reads as it changes, says so.
- During a match, an ongoing notification shows the server, round, countdown, score and place; it
  asks to be promoted to a Live Update on Android 16 and later, and shows only the round and
  countdown on a locked screen unless sensitive content is allowed there. The app asks for the
  notification permission once when a room opens; declining changes nothing else.
- A lost connection reconnects after 1, 2 and 4 seconds, then offers **Try again**; a connection
  counts as working only once the room answers, and the app pings it so a dead network is noticed.
  Leaving during a match asks first.
- Each server's emotes, match and settings drafts belong to that server: switching servers asks
  first when it would leave a match or discard unsaved settings, as on iPhone, and then ends them.
  Logging out ends everything of the account and clears the image caches.

## Shortcuts and About

Long-pressing the launcher icon offers **Search emotes** (the Emotes tab with search focused) and
**Play Guess**, matching the iPhone app's Siri shortcuts. They are dynamic shortcuts, so they follow
the build's application ID.

**About & legal**, in the Servers menu, shows the version, the
[Android app Terms](/Botge/legal/android-terms/) and
[Privacy Policy](/Botge/legal/android-privacy/), and the license. The build copies
`docs/ANDROID_TERMS.md`, `docs/ANDROID_PRIVACY.md` and `LICENSE.txt` into the app's assets, so the
app always shows the reviewed text. `npm run check:legal` in `docs/` fails when the generated site
pages are stale.

## Checks

- `.venv/bin/botge-dev android format` / `static` (ktlint, detekt with every rule that needs no type
  resolution, Android Lint with every check, all warnings as errors)
- `.venv/bin/botge-dev android test` (JVM, Robolectric and screenshot tests; 90% line coverage per
  class and 90% line and instruction coverage per module)
- `.venv/bin/botge-dev android screenshots --record` re-records the golden images; review every
  changed image before committing it.
- `.venv/bin/botge-dev android device` runs the emulator tests on a running emulator or device.
- `.venv/bin/botge-dev android ci` runs everything CI runs except the emulator tests.
- `.venv/bin/botge-dev android lock` refreshes the lockfiles after a dependency change.

CI runs `android ci` and the emulator tests on an Android 17 emulator for pull requests that touch
the app, and on every scheduled, manual and release run. The dependency audit scans the lockfiles
with OSV-Scanner. Dependabot proposes Gradle updates to `dev`.

## Advanced Protection

[Advanced Protection](https://developer.android.com/privacy-and-security/advanced-protection-mode)
is Android 16's counterpart to iOS Lockdown Mode. It blocks sideloading, turns off 2G, restricts USB
data and requires Play Protect. The app needs nothing it restricts: no WebView, no cleartext traffic
in release builds, and no dynamic code. It reads the mode with `QUERY_ADVANCED_PROTECTION_MODE` and
tells the user on the login screen that Discord's page may load more slowly in the browser. The
emulator tests turn the mode on with `cmd advanced_protection` and check that login still works.

Because Advanced Protection blocks sideloading, devices with it on install the app only from Google
Play or with `adb`.

## Distribution

Sideloaded builds need a signed APK. From September 2026 in some countries and 2027 worldwide,
Android requires apps installed on certified devices to come from a verified developer, sideloaded
ones included; `adb` installs stay allowed, and a free hobbyist account covers a small number of
devices. Publishing on Google Play needs a Play Console account; new personal accounts must run a
closed test with testers before release.

### Play listing

The listing text lives in `android/app/src/main/play/listings/en-US/` (title, short and full
description), in the layout Gradle Play Publisher reads; a unit test keeps it within Play's limits.
Phone and tablet screenshots come from the reviewed goldens in `android/app/src/test/screenshots/`.
Use the [Android app Privacy Policy](https://mrewyorg.github.io/Botge/legal/android-privacy/), or
the operator's own, as the privacy policy URL.

Answers for the Data safety form, matching that policy:

- **Data collected:** personal info, user IDs (the Discord account ID, sent to the operator's Botge
  server for app functionality and account management); app activity, other user-generated content
  (emote changes, settings and guesses, for app functionality). Nothing is collected for analytics,
  advertising or personalization.
- **Shared with third parties:** none. Requests to Discord and 7TV are made at the user's request
  and are not sharing under Play's definition.
- **Encrypted in transit:** yes (HTTPS and WSS only in release builds).
- **Deletion:** users log out and uninstall to remove device data; server data goes through the
  operator's request route described in the policy.

For the content rating, Botge shows emotes that server members add from 7TV, which Botge filters for
NSFW content, and has no chat between users beyond short guesses in Guess rooms.
