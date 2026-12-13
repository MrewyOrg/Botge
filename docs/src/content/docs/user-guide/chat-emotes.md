---
title: Chat Emotes & Stacks
description: Send, stack, shorten, and save 7TV emotes in Discord chat.
sidebar:
  order: 2
---

## `+emote` message composer & BotgeLang

When the host enables `BOTGE_ENABLE_PREFIX_COMPOSE=true` with Discord's Message Content intent (and
optionally `BOTGE_LANG_BIN` for BotgeLang transforms), you can compose and transform emotes directly
in chat:

- Start the message with `+` immediately followed by an emote or BotgeLang expression (for example
  `+KEKW`, `+wave hat`, or `+rotate(KEKW, 90) speed(catJam, 2) flipH(Pog)`).
- Messages starting with `+` followed by whitespace or `++` are ignored.
- Append `:1` through `:4` at the end to choose a provider scale (for example `+wave hat:3`).
- Use double quotes around emoticons containing parentheses inside operators (for example
  `+flipH(":)")`). Plain emoticons like `+:) (>_<)` work without quotes.
- Bot messages and webhooks are ignored; Botge replies without pinging the author.

| Operator        | Domain                    | Effect                                |
| --------------- | ------------------------- | ------------------------------------- |
| `rotate(e, a)`  | `90`, `180`, `270`        | Counter-clockwise rotation in $D_4$   |
| `flipH(e)`      | spatial                   | Horizontal reflection                 |
| `flipV(e)`      | spatial                   | Vertical reflection                   |
| `speed(e, k)`   | `0.25`–`8` (optional `x`) | Scales animated playback speed        |
| `reverse(e)`    | temporal                  | Reverses animated frame order         |
| `freeze(e, t)`  | `0`–`1`                   | Samples one static normalized frame   |
| `loop(e, n)`    | `1`–`8`                   | Repeats animation cycles in sequence  |
| `invert(e)`     | color                     | Inverts RGB channels preserving alpha |
| `grayscale(e)`  | color                     | Rec.709 grayscale preserving alpha    |
| `hue(e, deg)`   | signed integer degrees    | Shifts hue around the color wheel     |
| `tint(e, #hex)` | `#rrggbb`                 | Multiplies RGB channels by tint color |
| `opacity(e, p)` | `0`–`1`                   | Scales alpha opacity                  |

## `/emote-shortcuts`

Takes a space-separated list of emote names in `emotes` and returns the shortest unique prefix for
each emote in the current catalog.

## `/emote-stack`

Guild-only command for building and reusing private 7TV emote compositions:

- `/emote-stack new` — opens an interactive draft builder to preview and save a named stack.
- `/emote-stack list` — privately browse, edit, or delete your saved stacks in that server.
- `/emote-stack post <name>` — posts one of your saved stacks to the channel (with autocomplete).
