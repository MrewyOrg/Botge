---
title: Chat Emotes & Stacks
description: Send, stack, shorten, and save 7TV emotes in Discord chat.
sidebar:
  order: 2
---

## `/emote-compose`

Renders one or more emotes, Discord custom emoji, or Discord image URLs into a single attachment.

| Option     | Type    | Description                                                |
| ---------- | ------- | ---------------------------------------------------------- |
| `emotes`   | String  | Space-separated emote names, custom emoji, or Discord URLs |
| `size`     | Integer | Provider image scale (`1`–`4`; nearest available size)     |
| `fullsize` | Boolean | Use the largest available provider scale (up to `4`)       |
| `stretch`  | Boolean | Stretch overlay layers to fill their column                |

Autocomplete suggests matching emotes from the server's catalog as you type.

Every composed emote (including single `+emote` replies without a border) runs through always-on
normalization: shadow-safe perceptual `L2` contrast, multi-scale wavelet detail boost, browser-safe
WebP animation timing, upstream metadata stripping, and `Software=Botge` provenance stamping.

## `+emote` message shortcut

When the host enables `BOTGE_ENABLE_PREFIX_COMPOSE=true` with Discord's Message Content intent, you
can compose directly from a chat message without slash command syntax:

- Start the message with `+` immediately followed by the first token (for example `+KEKW` or
  `+wave hat`).
- Messages starting with `+` followed by whitespace or `++` are ignored.
- Append `:1` through `:4` at the end to choose a provider scale (for example `+wave hat:3`).
- Bot messages and webhooks are ignored; Botge replies without pinging the author.

## `/emote-shortcuts`

Takes a space-separated list of emote names in `emotes` and returns the shortest unique prefix for
each emote in the current catalog.

## `/emote-stack`

Guild-only command for building and reusing private 7TV emote compositions:

- `/emote-stack new` — opens an interactive draft builder to preview and save a named stack.
- `/emote-stack list` — privately browse, edit, or delete your saved stacks in that server.
- `/emote-stack post <name>` — posts one of your saved stacks to the channel (with autocomplete).
