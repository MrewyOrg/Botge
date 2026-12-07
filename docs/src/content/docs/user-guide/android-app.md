---
title: Android App
description:
  Manage Botge emotes, browse 7TV, change server settings, and play Guess with a match notification
  on Android.
sidebar:
  order: 5
---

Botge includes a native Android app (`android/`, Kotlin and Jetpack Compose) for Android 9 and
later. Like the iPhone, Mac and Windows apps, it connects to one self-hosted Botge instance when the
operator enables `BOTGE_APP_API=true` (alongside the Activity API credentials).

## Features

- **Discord sign-in**: Opens Discord in a browser tab using OAuth `identify` with PKCE. Tokens are
  encrypted with a key kept in the Android Keystore and are excluded from backups and device
  transfers.
- **Server catalog & 7TV discovery**: Search and filter your servers' emote catalogs, browse 7TV's
  Trending and Top rankings, and add or remove emotes (up to 12 at once) according to your server
  permissions. Server administrators can review the catalog history and restore an earlier version.
- **Server settings**: Administrators choose Botge's voice channel and channel status, the 7TV set
  that feeds the catalog, and who may manage emotes. Everyone picks their own emote border color.
  Changes apply only when you tap **Save**.
- **Guess rooms**: Create or join multiplayer Guess rooms with shareable room codes. (App rooms are
  separate from Discord Activity rooms.)
- **Match notification**: While a match runs, an ongoing notification shows the server, round,
  countdown, score and place, and becomes a Live Update on Android 16 and later. On a locked screen
  it shows only the round and countdown unless your lock screen allows sensitive content.
- **Shortcuts**: Long-press the app icon for **Search emotes** or **Play Guess**.
- **About & legal**: The Servers menu shows the version, the
  [Android App Terms](/Botge/legal/android-terms/), [Privacy Policy](/Botge/legal/android-privacy/),
  and the license.

On tablets and other wide windows, the navigation bar becomes a side rail and the Guess field
focuses itself when a round starts. The app follows your wallpaper's colors on Android 12 and later.
With Android's Advanced Protection turned on, the app works the same; the login screen notes that
Discord's page may load more slowly, and the app installs only from Google Play or with `adb`.

## Installing

The app is not on Google Play yet. Operators build it with their deployment's server URL and Discord
application ID, as described in the [Android developer guide](/Botge/development/android/).
