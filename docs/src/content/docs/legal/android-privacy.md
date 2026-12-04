---
title: Android App Privacy Policy
description: Privacy Policy for the Botge app for Android.
sidebar:
  order: 7
---

Last reviewed: 2026-12-04.

This policy covers the Botge app for Android: what the app keeps on your device and what it sends.
What happens on the Botge server after it receives a request is described in the
[Botge Privacy Policy](https://mrewyorg.github.io/Botge/legal/privacy/). The **operator** who built
your copy of the app runs that server and must publish a deployment-specific privacy notice; contact
them about your data. Discord separately processes data under its
[privacy policy](https://discord.com/privacy).

## No tracking

The app contains no analytics, advertising, crash reporting or tracking, does not link your data
with other companies' data, and does not sell or share data with data brokers. It sends data only to
the services named below, and only to do what you ask.

## Signing in

The app opens Discord's login page in an Auth Tab of your browser, or a Custom Tab where the browser
lacks Auth Tabs, which keeps your Discord password out of the app, and requests only the `identify`
scope. It exchanges the login code with Discord itself using PKCE and keeps the resulting access and
refresh tokens on that device, encrypted with a key held in the Android Keystore. They stay on that
device: the app excludes them from Android backups and device transfers. Logging out revokes the
access token when Discord is reachable and deletes both.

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

During a match, the app shows an ongoing notification with the server name, round, countdown, score
and place, if you allow notifications. It is created and updated on the device without a push server
and ends with the match. On a locked screen, Android shows only the round and countdown unless you
chose to show sensitive notification content there.

## Data on your device

The chosen server is kept in the app's private storage. Emote images are cached on the device until
the system removes them or you clear the app's storage in Android settings. None of this is included
in Android backups or device transfers.

## Other services

- **Discord** handles sign-in, token renewal and logout, and serves server icons.
- **7TV** serves emote images, and optional 7TV discovery sends your searches and filters directly
  from the device to 7TV.
- **Your browser** shows Discord's login page in an Auth Tab or Custom Tab, under its own policy.
- **Android** reports whether Advanced Protection is on; the app adapts to it on the device and
  sends that nowhere.

Discord and 7TV receive your device's network address and the requests the app makes, under their
own policies. The app does not send them your Discord token, except to Discord.

## Shortcuts

The app's shortcuts open emote search or Guess. They run on the device and send nothing.

## Children

The app is for people who are old enough to use Discord in their country, at least 13. It is not
directed to children and does not knowingly collect data from them.

## Your choices and requests

You can log out, turn off your emote border, turn off the app's notifications, clear the app's
storage, or uninstall the app at any time. Uninstalling removes its settings, tokens and cache from
the device; log out first so the access token is also revoked. The app creates no Botge account of
its own: you sign in with Discord, and you can remove Botge's access in Discord under Settings,
Authorized Apps.

For access, correction, export or deletion of data held on the Botge server, such as your account ID
in catalog history, contact the operator of the deployment your app connects to, privately, naming
the deployment and your Discord account.

## Changes

The operator should tell users about material changes to this policy. The date at the top shows when
it was last reviewed.
