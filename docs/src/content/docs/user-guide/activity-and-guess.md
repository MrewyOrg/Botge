---
title: Activity & Guess
description: Use Botge's Discord Activity to browse, compose, manage history, and play Guess.
sidebar:
  order: 3
---

Launch the Botge Activity from Discord's Activity launcher in any server or channel where Botge is
installed.

## Server catalog and composer

- **Live catalog**: Displays the server's active 7TV emotes and updates automatically over a
  WebSocket connection when the catalog changes.
- **Visual composer**: Select base and overlay emotes, adjust placement, preview the result, and
  copy or post compositions.
- **7TV discovery** (optional): Browse trending or top 7TV emotes and save additions to the server
  catalog when permitted.
- **Personal settings**: Customize your personal emote border color (keyed to your Discord user ID).

## Server settings and catalog history

Authorized members and server administrators can manage:

- **7TV set & role permissions**: Configure which roles may add or manage server emotes. Only the
  server's own roles can be selected.
- **Voice channel & status**: Choose a voice channel for Botge to join muted and set an optional
  channel status.
- **Catalog history**: Botge retains up to 32 managed catalog revisions per server, recording who
  made each edit and when. Current administrators can inspect and restore any saved revision. If the
  catalog was changed outside its history, for example by an older Botge after a rollback, ordinary
  edits are refused until an administrator restores a revision. When the operator has turned added
  emotes off, that restore keeps the current added emotes and restores only the settings.

## Guess game

Play multiplayer emote guessing inside the Activity:

- Players in the same Activity instance share an in-memory room.
- Each round reveals an emote with progressive blur reduction until someone guesses its name or time
  runs out.
- Players see each other's Discord account IDs, scores, round winners, and wrong guesses (truncated
  to 40 characters). Rooms close automatically when everyone leaves.
