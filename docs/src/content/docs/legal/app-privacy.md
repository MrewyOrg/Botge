---
title: App Privacy Policy
description: Privacy Policy for the Botge app for iPhone and Mac.
sidebar:
  order: 5
---

Last reviewed: 2026-12-04.

This policy covers the Botge app for iPhone and Mac: what the app keeps on your device and what it
sends. What happens on the Botge server after it receives a request is described in the
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/). The **operator** who built
your copy of the app runs that server and must publish a deployment-specific privacy notice; contact
them about your data. Discord separately processes data under its
[privacy policy](https://discord.com/privacy).

## No tracking

The app contains no analytics, advertising, crash reporting or tracking, does not link your data
with other companies' data, and does not sell or share data with data brokers. It sends data only to
the services named below, and only to do what you ask.

## Signing in

The app opens Discord's login page in the system sign-in sheet, which keeps your Discord password
out of the app, and requests only the `identify` scope. It exchanges the login code with Discord
itself using PKCE and keeps the resulting access and refresh tokens in the Keychain on that device.
They stay on that device: they are not synced through iCloud Keychain and do not move to a new
device through a backup or migration. Logging out revokes the access token when Discord is reachable
and deletes both.

## Data sent to the Botge server

The app talks to one Botge server, the operator's. It sends your Discord access token with each
request so the server can confirm who you are and which servers you can see or manage, as it does
for the Discord Activity. To list your servers, Botge checks your membership in each server it has
joined. It also sends the changes you make, such as emotes you add or remove, emote sources, roles
and voice settings, and your emote border color.

The server stores some of this with your Discord account ID: your emote border color, and, for each
catalog edit you make, a revision that records your account ID. Botge keeps the last 32 revisions
per server, and that server's administrators can see them in Catalog History. The server's logs,
retention and token handling are covered by the
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/).

## Guess

App players in the guessing game share a room with other app players, not with a Discord Activity.
Players in a room see each other's Discord account IDs, scores, round winners and shortened wrong
guesses. Botge keeps rooms, scores and wrong guesses only in memory while the room is open.

On iPhone, a match shows a Live Activity on the Lock Screen and in the Dynamic Island with the
server name, round, countdown, score and place. It is created and updated on the device without a
push server, so anyone who can see the locked phone can see it, and it ends with the match. With App
Lock on, it shows only the round and countdown; the server name and score are never handed to iOS.
The Mac app has no Live Activity.

## Data on your device

App settings, including the chosen server, stay on the device. Emote images are cached on the device
until you clear the cache in Settings or the system removes it. The last loaded server catalog and
7TV rankings are also cached so they show at once on the next launch; clearing the cache or logging
out deletes them.

## Other services

- **Discord** handles sign-in, token renewal and logout, and serves server icons.
- **7TV** serves emote images, and optional 7TV discovery sends your searches and filters directly
  from the device to 7TV.
- **Apple**: Face ID, Touch ID, passcodes and the Keychain work on the device; spoken Siri requests
  are handled by Apple.

Discord and 7TV receive your device's network address and the requests the app makes, under their
own policies. The app does not send them your Discord token, except to Discord.

## App Lock

With App Lock on, the app asks for Face ID, Touch ID, or your device passcode or Mac password. The
check is done by the system; Botge never receives biometric data or your password.

## Siri, Spotlight and Shortcuts

Siri, Spotlight and Shortcuts can open the app to search emotes or open Guess. A spoken search is
handled by Siri under Apple's terms, and the app receives only the search text, which stays on the
device.

## Children

The app is for people who are old enough to use Discord in their country, at least 13. It is not
directed to children and does not knowingly collect data from them.

## Your choices and requests

You can log out, clear the cache, turn off your emote border, turn off App Lock, or delete the app
at any time. Deleting the app removes its settings and cache from the device; log out first so the
Keychain tokens are revoked and deleted. The app creates no Botge account of its own: you sign in
with Discord, and you can remove Botge's access in Discord under Settings, Authorized Apps.

For access, correction, export or deletion of data held on the Botge server, such as your account ID
in catalog history, contact the operator of the deployment your app connects to, privately, naming
the deployment and your Discord account.

## Changes

The operator should tell users about material changes to this policy. The date at the top shows when
it was last reviewed.
