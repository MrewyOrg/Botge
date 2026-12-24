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
| Quantum sidecar     | 4 concurrent, 30 s deadline, 1 KiB body; 256 MiB + 32 MiB tmpfs  |
| Chemistry sidecar   | 4 concurrent, 3 s deadline, 256 KiB body; 256 MiB + 32 MiB tmpfs |
| Analysis sidecar    | 4 concurrent, 3 s deadline, 256 KiB body; 256 MiB + 32 MiB tmpfs |
| Robotics sidecar    | 4 concurrent, 60 s deadline, 256 MiB + 64 MiB tmpfs              |
| Orbital sidecar     | 4 concurrent, 60 s deadline, 256 MiB + 32 MiB tmpfs              |

Discord command rendering uses temporary files in `/tmp` (128 MiB tmpfs in Compose), a 5-second
FFprobe timeout per input, and a 25-second FFmpeg budget within a 40-second overall command
deadline. The default Compose stack limits the `botge` container to 512 MiB.

## Allocator and snapshot layout

- Native Rust builds use `mimalloc`; Miri uses the system allocator. In synthetic ARM64 DHI/musl
  benchmarks, `mimalloc` reduced median catalog/autocomplete/shortcut times by 30–41%, while peak
  benchmark RSS rose from ~4 MiB to 11 MiB. Approximate AMD64 runs
  ([below](#approximate-amd64-measurements)) show the same trade: 19–51% faster, with peak RSS up
  from 3.6–5.4 MiB to 7.5–13.0 MiB. Keep `mimalloc`.
- Catalog requests retain immutable `Arc<[Emote]>` provider snapshots instead of cloning cached
  records (12% faster on ARM64, 5% on AMD64). Callgrind identifies URL parsing/normalization as a
  remaining CPU cost.

## Native AMD64 validation

Production AMD64 latency and peak memory must be measured directly on a native AMD64 host matching
production CPU/memory limits. Record synthetic comparisons with:

```sh
.venv/bin/botge-dev agent compare-benchmarks record /tmp/botge-before.json 3
# After the candidate change, on the same machine and configuration:
.venv/bin/botge-dev agent compare-benchmarks record /tmp/botge-after.json 3
.venv/bin/botge-dev agent compare-benchmarks compare /tmp/botge-before.json /tmp/botge-after.json
```

### Approximate AMD64 measurements

Recorded on 2026-12-04 at commit `a128014` (source fingerprint `d74545af…`). These figures are
**approximate**: the host was a shared cloud x86_64 container (4 vCPU Intel Xeon @ 2.10 GHz, 15 GiB,
kernel 6.18, cgroup v1), not the production host. DHI images were unreachable from it, so the
benchmarks used the pinned `nightly-2026-11-23` toolchain (`rustc 1.102.0-nightly`) with the
`x86_64-unknown-linux-musl` target, `musl-gcc` 1.2.4, empty `RUSTFLAGS`, and the `bench` profile.
FFmpeg is not exercised by these benchmarks. Treat them as a cross-architecture sanity check, not as
production latency; compare changes only against recordings from the same host.

Medians of five `compare-benchmarks record` runs, with the range of per-run medians:

| Benchmark                | `mimalloc`          | System allocator      | Change |
| ------------------------ | ------------------- | --------------------- | ------ |
| `shared_catalog_request` | 1.54 ms (1.48–1.69) | 1.91 ms (1.86–2.07)   | −19%   |
| `cloned_catalog_request` | 1.62 ms (1.56–1.70) | 2.14 ms (2.06–2.34)   | −25%   |
| `browser_catalog`        | 1.56 ms (1.14–1.63) | 1.97 ms (1.87–2.77)   | −21%   |
| `autocomplete_catalog`   | 52.0 µs (48.2–62.2) | 105.0 µs (89.7–116.2) | −51%   |
| `unicode_shortcut`       | 745 ns (732–763)    | 1,086 ns (854–1,365)  | −31%   |

Peak memory per benchmark process (five runs each, median with range). RSS comes from
`/usr/bin/time`; the cgroup peak is `memory.max_usage_in_bytes` from the same binary run in a
container limited to 512 MiB (the production `mem_limit`), and excludes pages of the already-cached,
bind-mounted binary:

| Benchmark                | `mimalloc` RSS | `mimalloc` cgroup | System RSS | System cgroup |
| ------------------------ | -------------- | ----------------- | ---------- | ------------- |
| `shared_catalog_request` | 13.0 MiB       | 10.2 (9.9–11.9)   | 5.3 MiB    | 4.7 (4.4–4.9) |
| `cloned_catalog_request` | 12.8 MiB       | 10.1 (9.9–12.2)   | 5.4 MiB    | 4.7 (4.4–4.7) |
| `browser_catalog`        | 12.8 MiB       | 11.9 (9.9–12.2)   | 5.2 MiB    | 4.6 (4.4–4.7) |
| `autocomplete_catalog`   | 11.7 MiB       | 9.8 (9.6–10.0)    | 4.0 MiB    | 4.7 (4.4–4.9) |
| `unicode_shortcut`       | 7.5 MiB        | 5.9 (5.7–7.7)     | 3.6 MiB    | 4.7 (4.4–4.9) |

RSS varied by under 0.2 MiB across runs. Process CPU time was 1.5–4.8 s per benchmark, but libtest
adapts its iteration count, so CPU time is not a per-operation cost. All results stay far below the
512 MiB limit; the bot's runtime peak, including FFmpeg, still needs a live run on the production
host.

These results confirm the allocator and layout decisions above: `mimalloc` trades a few MiB of
retained memory for lower latency on both architectures, and retained snapshots remain faster than
cloning. The absolute AMD64 times are not comparable with the older ARM64 figures, which came from
different hardware and earlier fixtures.
