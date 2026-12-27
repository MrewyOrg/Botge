---
title: Project History
description:
  How Botge evolved from a 436-line JavaScript bot to a Rust workspace, native apps, and formally
  verified science verticals.
sidebar:
  order: 9
---

Botge began on October 27, 2024 as two plain JavaScript files (`index.js` and `c.js`, 436 lines
total). Across more than 1,410 commits (over 940 first-parent commits and 35 tags through December
2026), it grew in two distinct pacing regimes: 24 months of steady JavaScript and TypeScript
iteration (`833` first-parent commits by Tresster/Mrewy with early contributions from
`bob`/`gentlebob`), followed by over 35 days of AI-accelerated multi-platform engineering and formal
mathematical physics (over `105` first-parent pull requests across November and December 2026).

```mermaid
flowchart LR
  era1["Era 1: JS to Strict TS (Oct 2024 - Apr 2026)"]
  era2["Era 2: TS 7.0 & Activity (May - Nov 2026)"]
  era3["Era 3: Rust Rewrite v5 (Nov 2026)"]
  era4["Era 4: Go Origin & Native Apps (Nov - Dec 2026)"]
  era5["Era 5: Science & Lean 4 Proofs (Nov - Dec 2026)"]

  era1 --> era2 --> era3 --> era4
  era3 --> era5
```

## Era 1: From 436-line JavaScript to strict TypeScript (Oct 2024 – Apr 2026)

Botge started as a minimal `discord.js` script wiring hardcoded 7TV, BetterTTV, and FrankerFaceZ
emote endpoints alongside `/chatgpt` and `/translate`. Within days it gained TypeScript, linting,
and Docker Compose, then spent 18 months adding SQLite, Meilisearch, nginx caching, multi-guild
support, role permissions, Twitch clips, Gemini, DeepL, Reddit `/drama`, bookmarks, and quotes while
tightening compiler strictness.

| Date       | Ref                      | Milestone                                                |
| ---------- | ------------------------ | -------------------------------------------------------- |
| 2024-10-27 | [`543b9f33`][c-543b9f33] | First commit (`index.js` + `c.js`, 436 LOC)              |
| 2024-10-28 | [`4d4c6be5`][c-4d4c6be5] | TS migration; lint & Prettier ([`d2f8524c`][c-d2f8524c]) |
| 2024-10-29 | [`4ed0aa73`][c-4ed0aa73] | Initial Dockerfile and Docker Compose setup              |
| 2024-11-19 | [`72e0df86`][c-72e0df86] | Strict `tsconfig` and type-checked `tseslint` rules      |
| 2024-11-23 | [`197ce2da`][c-197ce2da] | 7TV/Tenor GIF URLs and Twitch clip search command        |
| 2024-11-25 | [`2ce3d155`][c-2ce3d155] | SQLite & Meilisearch ([`a567eaaa`][c-a567eaaa])          |
| 2024-11-26 | [`08885790`][c-08885790] | nginx reverse caching proxy for media                    |
| 2024-12-26 | [`72e89d2f`][c-72e89d2f] | Multi-channel & guild ([`dc359efb`][c-dc359efb])         |
| 2025-02-16 | [`9f97c7c6`][c-9f97c7c6] | Replaced Google Translate with DeepL API                 |
| 2025-05-06 | [`567e230a`][c-567e230a] | `/settings` command and role permission database         |
| 2025-05-20 | [`0c02d048`][c-0c02d048] | `/gemini` command; tests ([`b72d9795`][c-b72d9795])      |
| 2025-10-27 | [`c43eef93`][c-c43eef93] | Node 25 `sql.js`; refs ([`7aa31ca8`][c-7aa31ca8])        |
| 2025-11-02 | [`64d24c99`][c-64d24c99] | Reddit `/drama`; marks ([`474ab37b`][c-474ab37b])        |
| 2026-03-08 | [`5df63fce`][c-5df63fce] | Personal quote command bundle                            |
| 2026-04-12 | [`26acb5d6`][c-26acb5d6] | `Tresster` → `Mrewy`; Ollama ([`d6d5b76d`][c-d6d5b76d])  |
| 2026-04-20 | [`0837d32b`][c-0837d32b] | `v2.9.0` managers; DHI ([`fd4d3cc0`][c-fd4d3cc0])        |

## Era 2: Peak TypeScript, governance & AI inflection (May – Nov 10, 2026)

From May to early November 2026, engineering discipline hardened around `commitlint`, `node:sqlite`,
TypeScript 7.0, schema-validated `botge.config.json`, and Testcontainers integration tests. The
inflection point arrived on November 8 with `v4.0.0` (`#241`, 319 files), replacing the suffix tree
with live 7TV subscriptions, introducing initial `botge_control` deployment tooling, and adding the
Discord Activity browser two days before tagging `typescript-final`.

| Date       | Ref                      | Milestone                                              |
| ---------- | ------------------------ | ------------------------------------------------------ |
| 2026-05-08 | [`09245f4d`][c-09245f4d] | Conventional commits (`commitlint`) and git hooks      |
| 2026-05-13 | [`d27683b5`][c-d27683b5] | Switched SQLite storage from `sql.js` to `node:sqlite` |
| 2026-07-10 | [`fc739112`][c-fc739112] | TS 7.0 & JSON schema ([`1f899f66`][c-1f899f66])        |
| 2026-10-31 | [`cc5822ae`][c-cc5822ae] | Docker Compose integration tests with Testcontainers   |
| 2026-11-08 | [`9df5c347`][c-9df5c347] | `v4.0.0` (`#241`): live 7TV, `botge_control`           |
| 2026-11-10 | [`a843d792`][c-a843d792] | `#243`: Activity; [`typescript-final`][t-tsfinal]      |

## Era 3: The Rust rewrite & modular workspace (Nov 11–18, 2026)

On November 11, `v5.0.0` (`#244`) replaced the entire TypeScript bot with a Rust binary backed by
embedded `redb` storage (`+16,308 / -26,042` across 327 files—the highest total churn in repository
history). The cutover shed OpenAI, Ollama, DeepL, Meilisearch, and clip sprawl to focus on 7TV
emotes, bounded animated WebP rendering, Songbird voice, and the Activity, then split into layered
workspace crates with architecture tests and 95% per-file Rust coverage gates four days later.

| Date       | Ref                      | Milestone                                            |
| ---------- | ------------------------ | ---------------------------------------------------- |
| 2026-11-11 | [`d8832c1b`][c-d8832c1b] | `v5.0.0` (`#244`): Full TS to Rust + `redb` cutover  |
| 2026-11-14 | [`e27c6d80`][c-e27c6d80] | `v5.3.0` (`#252`): 90% gates (Rust & TS)             |
| 2026-11-15 | [`6d9998cc`][c-6d9998cc] | `v5.4.0` (`#253`): Modular `crates/` & 95% Rust gate |
| 2026-11-17 | [`c1abe714`][c-c1abe714] | `#278` Guess; live CI ([`d9eb023a`][c-d9eb023a])     |

## Era 4: Go origin, native apps & platform tooling (Nov 19 – Dec 10, 2026)

Exposing the bearer-only `/app/v1` API in `v6.0.0` turned Botge into a multi-platform suite: native
clients landed for iOS, macOS, Android, and Windows 11 within three weeks. In parallel, `v6.1.0`
standardized strictly on 7TV, moved the Activity origin onto signed Go on Cloud Run, replaced shell
scripts with the `botge-dev` Python CLI and Rust `botge-control` binary, adopted Starlight docs, and
locked every client decoder to Rust wire fixtures.

| Date       | Ref                      | Milestone                                             |
| ---------- | ------------------------ | ----------------------------------------------------- |
| 2026-11-19 | [`5a4293b9`][c-5a4293b9] | `v6.0.0` (`#282`): SwiftUI iOS app + `/app/v1` API    |
| 2026-11-23 | [`eb503d38`][c-eb503d38] | `v6.1.0` (`#291`): Go Cloud Run origin, restore, 7TV  |
| 2026-11-29 | [`748d5352`][c-748d5352] | `#301` quotes & `#302` ([`8e8e2e4b`][c-8e8e2e4b])     |
| 2026-12-01 | [`cbd24beb`][c-cbd24beb] | `#306`: Unified `botge-dev` Python CLI package        |
| 2026-12-02 | [`513ddbef`][c-513ddbef] | `#308`: Rust `botge-control` binary with rollbacks    |
| 2026-12-02 | [`34b9a650`][c-34b9a650] | `v7.1.0` (`#309`): Starlight documentation site       |
| 2026-12-04 | [`6f5e5ad4`][c-6f5e5ad4] | Extracted `botge-commands` crate from `botge-discord` |
| 2026-12-04 | [`d96e0c09`][c-d96e0c09] | `v7.2.0`: macOS & Android ([`2ead2360`][c-2ead2360])  |
| 2026-12-07 | [`2b495a33`][c-2b495a33] | `v7.3.0`: WinUI 3, .NET 11 ([`e529d261`][c-e529d261]) |
| 2026-12-10 | [`bbb7c189`][c-bbb7c189] | `#372`: Cross-client wire tests against Rust JSON     |

## Era 5: Science verticals & formal theory (Nov 27 – Dec 27, 2026)

Starting at `v7.0.0`, Botge became a vehicle for formalizing theoretical physics, chemistry, and
mathematics as runnable Discord commands. Optional CPU-only FastAPI sidecars pair with LaTeX
specifications, SymPy/Z3/mpmath verifiers, and zero-backdoor Lean 4 proofs spanning Q# entanglement
and Talbot circuits, a 32-substrate RDKit organic chemistry atlas, 1D harmonic path integrals,
$D$-dimensional $\mathrm{SU}(3)$ Wilson lattice gauge theory, 2D Yang–Mills, MuJoCo robotics,
chaotic planar three-body orbits, post-quantum cryptography, Hodge–Dirac and harmonic analysis
monographs, and The Botge Theorem on multi-scale compositing.

| Date       | Ref                      | Milestone                                               |
| ---------- | ------------------------ | ------------------------------------------------------- |
| 2026-11-27 | [`4535ed81`][c-4535ed81] | `v7.0.0` (`#297`): Quantum Q# sidecar `/quantum-emote`  |
| 2026-11-28 | [`f6e56ca5`][c-f6e56ca5] | `#299`: RDKit chemistry atlas & `/react-emote`          |
| 2026-11-29 | [`59ecf3b0`][c-59ecf3b0] | `#300` & `#371` Bell ([`eafad0dd`][c-eafad0dd])         |
| 2026-12-01 | [`ddc20900`][c-ddc20900] | `#305` Lean 4; restore ([`4b741ab0`][c-4b741ab0])       |
| 2026-12-11 | [`a86e2920`][c-a86e2920] | `v7.4.0` (`#388`): Full Quantum spec proved in Lean 4   |
| 2026-12-12 | [`07656227`][c-07656227] | `#393`: Harmonic path integral & `/path-emote`          |
| 2026-12-13 | [`5d2c55a1`][c-5d2c55a1] | `#399`: 2D $\mathrm{SU}(3)$ gauge theory (`+36k` LOC)   |
| 2026-12-13 | [`4eb5eef5`][c-4eb5eef5] | `#400`: $D$-dim $\mathrm{SU}(3)$ OS, cluster, gap       |
| 2026-12-14 | [`add33cbf`][c-add33cbf] | `v7.5.0` (`#412`): 5-kernel replay & dual-theme PDFs    |
| 2026-12-15 | [`500ef25e`][c-500ef25e] | `#416`: `/gauge-emote` mosaic and confine               |
| 2026-12-18 | [`c5157edb`][c-c5157edb] | `#423`: MuJoCo robotics arm & `/robot-emote`            |
| 2026-12-19 | [`2d7b16d1`][c-2d7b16d1] | `#432`: Three-body LogH orbits & `/orbit-emote`         |
| 2026-12-19 | [`4a991ef2`][c-4a991ef2] | `#433`: Analysis Part IV 2D Yang–Mills proofs           |
| 2026-12-20 | [`06faae34`][c-06faae34] | `#434`: Hybrid PQC crypto & proofs for `botge-control`  |
| 2026-12-20 | [`3d7e121b`][c-3d7e121b] | `#437` Talbot; Grover/Hückel ([`1fc4874f`][c-1fc4874f]) |
| 2026-12-22 | [`da042bff`][c-da042bff] | `#448` Book Two Hodge–Dirac ([`6b6e09c4`][c-6b6e09c4])  |
| 2026-12-26 | [`dea2554e`][c-dea2554e] | `#461`: Analysis Book Three harmonic & paradiff         |
| 2026-12-27 | [`11061dd2`][c-11061dd2] | `#462` Theorem & norm ([`8877804c`][c-8877804c])        |

## Architecture & stack evolution

| Layer        | Early JS/TS (2024–2025)     | Current (Dec 2026)                                |
| ------------ | --------------------------- | ------------------------------------------------- |
| Bot runtime  | Node.js (`discord.js`)      | Rust workspace (`crates/botge*`, Serenity + Axum) |
| Persistence  | `filedb` → `better-sqlite3` | Embedded `redb` (via `sql.js` → `node:sqlite`)    |
| Emotes       | 7TV, BTTV, FFZ polling      | 7TV-only live EventAPI subscriptions + FFmpeg     |
| Activity     | None → Cloudflare Worker    | TypeScript/SCSS Vite bundle + signed Go Cloud Run |
| Clients      | Discord chat commands       | Chat, Activity, iOS, macOS, Android, Windows 11   |
| Ops & docs   | Manual Docker + GitBook     | `botge-control` (Rust), `botge-dev`, Starlight    |
| Verification | Manual checks → Vitest      | 95% Rust / 90% TS, Miri, Testcontainers, Lean 4   |

## Major release tags

| Tag                             | Date       | Headline shift                                   |
| ------------------------------- | ---------- | ------------------------------------------------ |
| [`v2.9.0`][t-v290]              | 2026-04-20 | Manager-class TS refactor after `Mrewy` rebrand  |
| [`v3.0.1`][t-v301]              | 2026-06-15 | `node:sqlite` + git hooks + strict TS baseline   |
| [`v4.0.0`][t-v400]              | 2026-11-08 | Live 7TV subscriptions, `botge_control`          |
| [`typescript-final`][t-tsfinal] | 2026-11-10 | Final TypeScript snapshot with Activity & banner |
| [`v5.0.0`][t-v500]              | 2026-11-11 | Complete Rust + `redb` bot cutover               |
| [`v5.4.0`][t-v540]              | 2026-11-15 | Modular Rust crate workspace + 95% coverage gate |
| [`v6.0.0`][t-v600]              | 2026-11-19 | Native SwiftUI iOS app + bearer `/app/v1` API    |
| [`v6.1.0`][t-v610]              | 2026-11-23 | Signed Go origin, restore history, 7TV-only      |
| [`v7.0.0`][t-v700]              | 2026-11-27 | Quantum Q# sidecar & `/quantum-emote`            |
| [`v7.1.0`][t-v710]              | 2026-12-02 | Starlight docs, `botge-control`, `botge-dev`     |
| [`v7.2.0`][t-v720]              | 2026-12-05 | Native macOS & Android apps                      |
| [`v7.3.0`][t-v730]              | 2026-12-09 | Native Windows 11 WinUI 3 app (.NET 11 / C# 15)  |
| [`v7.4.0`][t-v740]              | 2026-12-12 | Full Quantum Lean proofs, bearer auth & checks   |
| [`v7.5.0`][t-v750]              | 2026-12-14 | Analysis sidecar, 5-kernel replay & dual PDFs    |

## Updating this page

Add entries when Botge ships a major release, architectural pivot, new client stack, or science
vertical. Keep GitHub commit and tag URLs as reference definitions at the bottom of this file so
every line stays within the 100-character `markdownlint` limit.

[c-543b9f33]: https://github.com/MrewyOrg/Botge/commit/543b9f33
[c-4d4c6be5]: https://github.com/MrewyOrg/Botge/commit/4d4c6be5
[c-d2f8524c]: https://github.com/MrewyOrg/Botge/commit/d2f8524c
[c-4ed0aa73]: https://github.com/MrewyOrg/Botge/commit/4ed0aa73
[c-72e0df86]: https://github.com/MrewyOrg/Botge/commit/72e0df86
[c-197ce2da]: https://github.com/MrewyOrg/Botge/commit/197ce2da
[c-2ce3d155]: https://github.com/MrewyOrg/Botge/commit/2ce3d155
[c-a567eaaa]: https://github.com/MrewyOrg/Botge/commit/a567eaaa
[c-08885790]: https://github.com/MrewyOrg/Botge/commit/08885790
[c-72e89d2f]: https://github.com/MrewyOrg/Botge/commit/72e89d2f
[c-dc359efb]: https://github.com/MrewyOrg/Botge/commit/dc359efb
[c-9f97c7c6]: https://github.com/MrewyOrg/Botge/commit/9f97c7c6
[c-567e230a]: https://github.com/MrewyOrg/Botge/commit/567e230a
[c-0c02d048]: https://github.com/MrewyOrg/Botge/commit/0c02d048
[c-b72d9795]: https://github.com/MrewyOrg/Botge/commit/b72d9795
[c-c43eef93]: https://github.com/MrewyOrg/Botge/commit/c43eef93
[c-7aa31ca8]: https://github.com/MrewyOrg/Botge/commit/7aa31ca8
[c-64d24c99]: https://github.com/MrewyOrg/Botge/commit/64d24c99
[c-474ab37b]: https://github.com/MrewyOrg/Botge/commit/474ab37b
[c-5df63fce]: https://github.com/MrewyOrg/Botge/commit/5df63fce
[c-26acb5d6]: https://github.com/MrewyOrg/Botge/commit/26acb5d6
[c-d6d5b76d]: https://github.com/MrewyOrg/Botge/commit/d6d5b76d
[c-0837d32b]: https://github.com/MrewyOrg/Botge/commit/0837d32b
[c-fd4d3cc0]: https://github.com/MrewyOrg/Botge/commit/fd4d3cc0
[c-09245f4d]: https://github.com/MrewyOrg/Botge/commit/09245f4d
[c-d27683b5]: https://github.com/MrewyOrg/Botge/commit/d27683b5
[c-fc739112]: https://github.com/MrewyOrg/Botge/commit/fc739112
[c-1f899f66]: https://github.com/MrewyOrg/Botge/commit/1f899f66
[c-cc5822ae]: https://github.com/MrewyOrg/Botge/commit/cc5822ae
[c-9df5c347]: https://github.com/MrewyOrg/Botge/commit/9df5c347
[c-a843d792]: https://github.com/MrewyOrg/Botge/commit/a843d792
[c-d8832c1b]: https://github.com/MrewyOrg/Botge/commit/d8832c1b
[c-e27c6d80]: https://github.com/MrewyOrg/Botge/commit/e27c6d80
[c-6d9998cc]: https://github.com/MrewyOrg/Botge/commit/6d9998cc
[c-c1abe714]: https://github.com/MrewyOrg/Botge/commit/c1abe714
[c-d9eb023a]: https://github.com/MrewyOrg/Botge/commit/d9eb023a
[c-5a4293b9]: https://github.com/MrewyOrg/Botge/commit/5a4293b9
[c-eb503d38]: https://github.com/MrewyOrg/Botge/commit/eb503d38
[c-748d5352]: https://github.com/MrewyOrg/Botge/commit/748d5352
[c-8e8e2e4b]: https://github.com/MrewyOrg/Botge/commit/8e8e2e4b
[c-cbd24beb]: https://github.com/MrewyOrg/Botge/commit/cbd24beb
[c-513ddbef]: https://github.com/MrewyOrg/Botge/commit/513ddbef
[c-34b9a650]: https://github.com/MrewyOrg/Botge/commit/34b9a650
[c-6f5e5ad4]: https://github.com/MrewyOrg/Botge/commit/6f5e5ad4
[c-d96e0c09]: https://github.com/MrewyOrg/Botge/commit/d96e0c09
[c-2ead2360]: https://github.com/MrewyOrg/Botge/commit/2ead2360
[c-2b495a33]: https://github.com/MrewyOrg/Botge/commit/2b495a33
[c-e529d261]: https://github.com/MrewyOrg/Botge/commit/e529d261
[c-bbb7c189]: https://github.com/MrewyOrg/Botge/commit/bbb7c189
[c-4535ed81]: https://github.com/MrewyOrg/Botge/commit/4535ed81
[c-f6e56ca5]: https://github.com/MrewyOrg/Botge/commit/f6e56ca5
[c-59ecf3b0]: https://github.com/MrewyOrg/Botge/commit/59ecf3b0
[c-eafad0dd]: https://github.com/MrewyOrg/Botge/commit/eafad0dd
[c-ddc20900]: https://github.com/MrewyOrg/Botge/commit/ddc20900
[c-4b741ab0]: https://github.com/MrewyOrg/Botge/commit/4b741ab0
[c-a86e2920]: https://github.com/MrewyOrg/Botge/commit/a86e2920
[c-07656227]: https://github.com/MrewyOrg/Botge/commit/07656227
[c-5d2c55a1]: https://github.com/MrewyOrg/Botge/commit/5d2c55a1
[c-4eb5eef5]: https://github.com/MrewyOrg/Botge/commit/4eb5eef5
[c-add33cbf]: https://github.com/MrewyOrg/Botge/commit/add33cbf
[c-500ef25e]: https://github.com/MrewyOrg/Botge/commit/500ef25e
[c-c5157edb]: https://github.com/MrewyOrg/Botge/commit/c5157edb
[c-2d7b16d1]: https://github.com/MrewyOrg/Botge/commit/2d7b16d1
[c-4a991ef2]: https://github.com/MrewyOrg/Botge/commit/4a991ef2
[c-06faae34]: https://github.com/MrewyOrg/Botge/commit/06faae34
[c-3d7e121b]: https://github.com/MrewyOrg/Botge/commit/3d7e121b
[c-1fc4874f]: https://github.com/MrewyOrg/Botge/commit/1fc4874f
[c-da042bff]: https://github.com/MrewyOrg/Botge/commit/da042bff
[c-6b6e09c4]: https://github.com/MrewyOrg/Botge/commit/6b6e09c4
[c-dea2554e]: https://github.com/MrewyOrg/Botge/commit/dea2554e
[c-11061dd2]: https://github.com/MrewyOrg/Botge/commit/11061dd2
[c-8877804c]: https://github.com/MrewyOrg/Botge/commit/8877804c
[t-v290]: https://github.com/MrewyOrg/Botge/releases/tag/v2.9.0
[t-v301]: https://github.com/MrewyOrg/Botge/releases/tag/v3.0.1
[t-v400]: https://github.com/MrewyOrg/Botge/releases/tag/v4.0.0
[t-tsfinal]: https://github.com/MrewyOrg/Botge/releases/tag/typescript-final
[t-v500]: https://github.com/MrewyOrg/Botge/releases/tag/v5.0.0
[t-v540]: https://github.com/MrewyOrg/Botge/releases/tag/v5.4.0
[t-v600]: https://github.com/MrewyOrg/Botge/releases/tag/v6.0.0
[t-v610]: https://github.com/MrewyOrg/Botge/releases/tag/v6.1.0
[t-v700]: https://github.com/MrewyOrg/Botge/releases/tag/v7.0.0
[t-v710]: https://github.com/MrewyOrg/Botge/releases/tag/v7.1.0
[t-v720]: https://github.com/MrewyOrg/Botge/releases/tag/v7.2.0
[t-v730]: https://github.com/MrewyOrg/Botge/releases/tag/v7.3.0
[t-v740]: https://github.com/MrewyOrg/Botge/releases/tag/v7.4.0
[t-v750]: https://github.com/MrewyOrg/Botge/releases/tag/v7.5.0
