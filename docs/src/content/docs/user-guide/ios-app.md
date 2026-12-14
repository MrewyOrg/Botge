---
title: iOS & Mac App
description:
  Manage Botge emotes, play Guess, and track rounds with a Live Activity on iPhone, or use the
  native Mac app.
sidebar:
  order: 4
---

Botge includes a native SwiftUI iOS app (`ios/`, powered by `BotgeKit`) that connects to a
self-hosted Botge instance when the operator enables `BOTGE_APP_API=true` (alongside the Activity
API credentials).

## Features

- **Discord sign-in**: Opens Discord's system sign-in sheet using OAuth `identify` with PKCE. Access
  and refresh tokens stay in the device Keychain and are excluded from iCloud and backups.
- **Server catalog, preview & `/emote-compose`**: Browse your servers' emote catalogs, search 7TV
  trending/top feeds, build `/emote-compose` stacks with a live preview, and manage emotes according
  to your server permissions.
- **Server settings & history**: Administrators configure Botge's voice channel and channel status,
  7TV set, and manager roles, and can inspect and restore catalog revisions. Everyone can pick their
  emote border color.
- **Guess rooms**: Create or join multiplayer Guess rooms with shareable room codes. (iOS rooms are
  separate from Discord Activity rooms.)
- **Live Activity**: Displays the active Guess round, countdown, score, and place on the Lock Screen
  and Dynamic Island. When **App Lock** is enabled, the Live Activity hides the server name and
  score, showing only the round and countdown.
- **Siri, Spotlight & Shortcuts**: Open Botge directly to emote search or the Guess tab.

## On the Mac

The same app runs natively on macOS 27 and later. Features sit in a sidebar (Emotes, Guess, Server)
and Settings opens in its own window with ⌘,. The menu bar adds shortcuts: ⌘1–⌘3 switch sections, ⌘F
searches emotes, ⌘R refreshes, ⇧⌘C copies the selected emote's name, and the Emotes menu switches
servers. Right-click an emote for its actions. App Lock uses Touch ID or your login password. The
Mac has no Live Activities, so Guess shows only in the window.

## Signing and distribution

Builds signed with a free Apple ID run on the signer's own devices and expire after seven days.
Public distribution requires the operator to accept Apple's Developer Program and App Store terms
and configure the app to point at their Botge server URL.
