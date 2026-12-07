---
title: Windows App Privacy Policy
description: Privacy Policy for the Botge app for Windows.
sidebar:
  order: 9
---

Last reviewed: 2026-12-07.

This policy covers the Botge app for Windows: what the app keeps on your device and what it sends.
What happens on the Botge server after it receives a request is described in the
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/). The **operator** who
provides your copy of the app runs that server and must publish a deployment-specific privacy
notice; contact them about your data. Discord separately processes data under its
[privacy policy](https://discord.com/privacy).

## No tracking

The app contains no analytics, advertising, crash reporting or tracking, does not link your data
with other companies' data, and does not sell or share data with data brokers. It sends data only to
the services named below, and only to do what you ask.

## Signing in

The app opens Discord's login page in your system browser, which keeps your Discord password out of
the app, and requests only the `identify` scope. It exchanges the login code with Discord itself
using PKCE and encrypts the resulting access and refresh tokens for the signed-in Windows user with
Windows Data Protection (DPAPI, `Windows.Security.Cryptography.DataProtection`) in
`%LOCALAPPDATA%\Botge\secrets\`. They are not written to roaming settings or logs. Logging out
revokes the access token when Discord is reachable and deletes both.

## Data sent to the Botge server

The app talks to one Botge server, the operator's. It sends your Discord access token with each
request so the server can confirm who you are and which servers you can see or manage, as it does
for the Discord Activity. To list your servers, Botge checks your membership in each server it has
joined. It also sends the changes you make, such as emotes you add or remove, emote sources, roles
and voice settings, and your emote border color. To fill the voice-channel and role pickers, it
loads the channels Botge can join and the server's roles. While a catalog is open, it asks the
server for a one-use watch ticket and sends that ticket on a WebSocket so the catalog can update.

The server stores some of this with your Discord account ID: your emote border color, and, for each
catalog edit you make, a revision that records your account ID. Botge keeps the last 32 revisions
per server, and that server's administrators can open that catalog history and restore an earlier
revision. The server's logs, retention and token handling are covered by the
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/).

## Guess

App players in the guessing game share a room with other app players, not with a Discord Activity.
Players in a room see each other's Discord account IDs, scores, round winners and shortened wrong
guesses. Botge keeps rooms, scores and wrong guesses only in memory while the room is open. While a
match is running, the app posts a Windows notification with the round phase, round number and emote
hint. When App Lock is on, that notification leaves out your place. Windows may show the
notification on the lock screen if you allow lock-screen notifications.

## Data on your device

The Botge deployment URL and Discord application ID are read from `botge.local.json` next to the
app. Your App Lock toggle and timeout, light or dark theme preference, window size and maximized
state, and last selected server ID are saved locally in `%LOCALAPPDATA%\Botge\preferences.json`.
Cached server lists and emote catalogs are stored locally in `%LOCALAPPDATA%\Botge\cache\snapshots\`
so the app starts quickly before refreshing from the server. Emote images are decoded and cached in
a bounded in-memory cache while open. The voice-channel and role lists used by the pickers stay in
memory until you leave the server. Encrypted tokens stay in `%LOCALAPPDATA%\Botge\secrets\`. App
Lock, when you turn it on or off, asks Windows Hello on this PC. The app does not receive your
biometric data or PIN.

## Other services

- **Discord** handles sign-in, token renewal, logout, and server icons served from
  `cdn.discordapp.com`.
- **7TV** serves emote images, and 7TV discovery sends your searches and filters directly from the
  PC to 7TV.
- **Your browser** shows Discord's login page, under its own policy.
- **Windows** reports whether Animation effects are on; the app uses that on the device and sends it
  nowhere.

Discord and 7TV receive your device's network address and the requests the app makes, under their
own policies. The app does not send them your Discord token, except to Discord.

## Children

The app is for people who are old enough to use Discord in their country, at least 13. It is not
directed to children and does not knowingly collect data from them.

## Your choices and requests

You can sign out, turn off your emote border, clear cached snapshots and images in **Settings**,
turn off App Lock, turn off Windows notifications for the app, or remove the app and
`%LOCALAPPDATA%\Botge\` at any time. Signing out revokes your access token when reachable and
deletes your local tokens and snapshots. You can also remove Botge's access in Discord under
Settings, Authorized Apps.

For access, correction, export or deletion of data held on the Botge server, such as your account ID
in catalog history, contact the operator who runs your deployment, privately, naming the deployment
and your Discord account. The
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/) describes those requests.

## Changes

The operator should tell users about material changes to this policy. The date at the top shows when
it was last reviewed.
