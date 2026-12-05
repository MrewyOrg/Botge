---
title: Quotes & Server Tools
description: Personal quotes, channel message cleanup, and voice channel presence.
sidebar:
  order: 7
---

## Personal quotes

Save message text privately and repost it later without sending Discord mentions:

- **Save Quote** (message context menu): Opens a 2-minute modal to name and save the selected
  message's text to your personal collection in `redb`.
- **`/quote <name>`**: Posts one of your saved quotes in the current conversation (with
  autocomplete).
- **`/quote-list`**: Opens a private paginated browser where you can inspect and delete your saved
  quotes.
- **Delete Saved Quote** (message context menu): Removes a saved quote matching the selected
  message's text.

## `/clear-messages`

Guild-only moderation command requiring **Administrator** permission. Fetches channel history,
confirms with the administrator, and deletes earlier **unpinned** messages in the current channel.

## Voice channel presence

Configured from the Discord Activity server settings:

- Botge joins the selected voice channel **muted** and never records or transcribes audio.
- Operators/admins can set an optional voice channel status string and toggle it on or off.
