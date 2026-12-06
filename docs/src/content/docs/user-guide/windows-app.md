---
title: Windows App
description: Manage Botge emotes, browse 7TV, change server settings, and play Guess on Windows 11.
sidebar:
  order: 6
---

Botge includes a native Windows app (`windows/`, C# and WinUI 3) for Windows 11. Like the iPhone,
Mac and Android apps, it connects to one self-hosted Botge instance when the operator enables
`BOTGE_APP_API=true`.

## Features

- **Discord sign-in**: Opens Discord in the system browser using OAuth `identify` with PKCE. Tokens
  stay in Credential Locker for the signed-in Windows user.
- **Server catalog and 7TV discovery**: Search the server's emote catalog, browse 7TV Trending, and
  add or remove emotes (up to 12 at once) according to your permissions.
- **Server settings**: Administrators choose Botge's voice channel and channel status, the 7TV set
  that feeds the catalog, and who may manage emotes. They can review catalog history and restore an
  earlier revision. Everyone picks their own emote border color. Changes apply only when you choose
  **Save**.
- **Guess rooms**: Create or join multiplayer Guess rooms with shareable room codes. App rooms are
  separate from Discord Activity rooms. A Windows notification shows the round and can appear on the
  lock screen. App Lock hides your place in that notification.
- **App Lock**: About can require Windows Hello when the app opens or returns from the background.
- **Shortcuts**: Ctrl+1–3 switch sections, Ctrl+, opens settings, Ctrl+F searches, Ctrl+R refreshes,
  and Ctrl+Shift+C copies the selected emote's name.
- **About and legal**: About shows the version, the
  [Windows App Terms](/Botge/legal/windows-terms/), [Privacy Policy](/Botge/legal/windows-privacy/),
  and the license.

The window follows the system light and dark theme and uses a Mica backdrop. Animated emotes play
unless Windows Animation effects are turned off, in which case the app shows the first frame.

## Installing

An operator builds the app. There is no Microsoft Store listing. Copy
`windows/botge.local.example.json` to `botge.local.json`, set the server URL and Discord application
ID, and publish a self-contained folder for `win-x64` or `win-arm64`. Register the loopback redirect
on the same Discord application the phone apps use, with **Public Client** enabled.
