---
title: Quotes & Server Tools
description: Personal quotes, channel message cleanup, and voice channel presence.
sidebar:
  order: 8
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

If a quote form is rejected, for example because the name is taken or the delete confirmation was
mistyped, Botge shows the reason with a **Try again** button that reopens the same form.

## `/clear-messages`

Guild-only moderation command requiring **Administrator** permission. Fetches channel history,
confirms with the administrator, and deletes earlier **unpinned** messages in the current channel.
The administrator confirms by answering `yes` in any letter case within 60 seconds.

## Voice channel presence

Configured from the Discord Activity or the iPhone, Mac, Android, and Windows apps' Server settings:

- Botge joins the selected voice channel **muted** and never records or transcribes audio.
- Operators/admins can set an optional voice channel status string and toggle it on or off.
