---
title: Resource Usage & Limits
description: Runtime bounds, allocator benchmarks, cache layout, and native AMD64 validation.
sidebar:
  order: 6
---

## Runtime limits

| Resource            | Per-process bound                                                |
| ------------------- | ---------------------------------------------------------------- |
| `redb` cache        | Configured at 8 MiB                                              |
| Activity requests   | 8 admitted requests, at most 2 per credential; 4 KiB bodies      |
| Provider snapshots  | 64 cached feeds, each with a 4 MiB response limit                |
| Provider refreshes  | 16 in flight, shared across requests for the same feed           |
| 7TV live updates    | 1 WebSocket for cached 7TV sets, with a 1 MiB message limit      |
| Emote rendering     | 5 admitted renders, 4 concurrent downloads per render            |
| Composition files   | 32 inputs, 2 MiB each and 20 MiB combined                        |
| Decoded inputs      | 4 Mi pixels per image; 16 Mi combined; 256 Mi frame-pixels       |
| Guessing game       | 32 rooms of 25 players, 256 connections, 1x 2 MiB image per room |
| Quote controls      | 512 browsers and 512 forms, with 16 of each per account          |
| Stack controls      | 512 active controls, up to 16 per account                        |
| Rendered attachment | At most 20 MiB (plus Discord's reported upload limit)            |
| Quantum sidecar     | 4 concurrent requests, 3 s deadline; 256 MiB container limit     |
| Chemistry sidecar   | 4 concurrent, 3 s deadline, 256 KiB body; 256 MiB + 32 MiB tmpfs |

Discord command rendering uses temporary files in `/tmp` (128 MiB tmpfs in Compose), a 5-second
FFprobe timeout per input, and a 25-second FFmpeg budget within a 40-second overall command
deadline. The default Compose stack limits the `botge` container to 512 MiB.

## Allocator and snapshot layout

- Native Rust builds use `mimalloc`; Miri uses the system allocator. In synthetic ARM64 DHI/musl
  benchmarks, `mimalloc` reduced median catalog/autocomplete/shortcut times by 30–41%, while peak
  benchmark RSS rose from ~4 MiB to 11 MiB.
- Catalog requests retain immutable `Arc<[Emote]>` provider snapshots instead of cloning cached
  records. Callgrind identifies URL parsing/normalization as a remaining CPU cost.

## Native AMD64 validation

Production AMD64 latency and peak memory must be measured directly on a native AMD64 host matching
production CPU/memory limits. Record synthetic comparisons with:

```sh
.venv/bin/botge-dev agent compare-benchmarks record /tmp/botge-before.json 3
# After the candidate change, on the same machine and configuration:
.venv/bin/botge-dev agent compare-benchmarks record /tmp/botge-after.json 3
.venv/bin/botge-dev agent compare-benchmarks compare /tmp/botge-before.json /tmp/botge-after.json
```
