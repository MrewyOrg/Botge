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

- **Discord sign-in**: Opens Discord in the system browser from a dedicated sign-in screen (with
  cancel and timeout) using OAuth `identify` and PKCE. Tokens are encrypted for the signed-in
  Windows user with Windows Data Protection (DPAPI).
- **Server switcher**: Switch servers with Discord icons from the navigation sidebar. Your last
  selected server and local catalog snapshots are remembered for faster startup.
- **Server catalog, preview, and `/emote-compose`**: Switch between **Server**, **Added only**,
  **7TV Trending**, and **7TV Top** tabs with search, comma-separated tag, motion, and overlay
  filters, open in-page animated emote previews with links, build up to 32 `/emote-compose` layers
  with a live animated preview, and use **Select** mode to add or remove up to 12 emotes at once
  according to your permissions.
- **Server settings and history**: Administrators choose Botge's voice channel and channel status,
  the 7TV set that feeds the catalog, and who may manage emotes, and can inspect and restore catalog
  and voice settings, and can inspect and restore catalog revisions inside the shell. Everyone picks
  their own emote border color with the color picker or hex field. Changes apply only when you
  choose **Save**, and leaving **Server settings** or closing the window while unsaved edits or an
  active Guess room are open asks for confirmation first.
- **Guess rooms**: Create or join multiplayer Guess rooms, copy room codes, follow a live round
  countdown, and get Windows toast updates. App Lock hides your place in that notification.
- **Settings**: Choose **System**, **Light**, or **Dark** appearance, turn Windows Hello App Lock on
  or off, clear cached emotes and server snapshots, sign out, and open the version,
  [Windows App Terms](/Botge/legal/windows-terms/), [Privacy Policy](/Botge/legal/windows-privacy/),
  and license links.
- **Shortcuts**: Ctrl+1–3 switch sections, Ctrl+, opens settings, Ctrl+F searches, Ctrl+R refreshes,
  and Ctrl+Shift+C copies the selected emote's name.

The window uses a Mica backdrop with a custom Windows 11 title bar, syncs caption button colors with
Light and Dark themes, remembers its size and maximized state across launches, and renders
animations unless Windows Animation effects are turned off, in which case the app shows the first
frame.

## Installing

An operator builds the app; see the [Windows setup guide](/Botge/development/windows/). There is no
Microsoft Store listing. Copy `windows/botge.local.example.json` to `windows/botge.local.json`, set
the server URL and Discord application ID, and run `botge-dev windows publish --sign` to build and
self-sign `Botge-win-x64.msix` and `Botge-win-arm64.msix` (which bundle the Windows App SDK
self-contained and require the .NET 11 Desktop Runtime). Trust `windows/signing/Botge.cer` once in
**Local Machine -> Trusted People** before installing the `.msix`. Packaged MSIX builds with
`redirectPort` set to `null` use `discord-<APP_ID>:/authorize/callback` on the same Discord
application the phone apps use (with **Public Client** enabled); pinned `redirectPort` values and
unpackaged development builds use `http://127.0.0.1:<port>/callback`.
