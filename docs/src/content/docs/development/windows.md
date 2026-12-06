---
title: Windows App (WinUI 3)
description: .NET 10 setup, Discord PKCE login, emote and 7TV clients, and the Windows checks.
sidebar:
  order: 6
---

The Windows app targets Windows 11 (build 22621) and talks to a single Botge deployment over
`/app/v1` when `BOTGE_APP_API=true`. It is native C# with WinUI 3. `Botge.Core` has no Windows SDK
dependency, so its tests run on macOS. The window builds on Windows.

## Layout

| Path                       | Contents                                                      |
| -------------------------- | ------------------------------------------------------------- |
| `Botge.Core/`              | Configuration, PKCE, API, 7TV, compose, snapshot cache, Guess |
| `Botge.Core.Tests/`        | xUnit tests with a scripted handler and loopback              |
| `Botge.App/`               | WinUI pages, DPAPI token store, preferences, image cache      |
| `Botge.App.Tests/`         | SkiaSharp frame, preference, and cache tests; run on Windows  |
| `Directory.Packages.props` | Every NuGet version                                           |
| `packages.lock.json`       | Locked dependency versions, one per project                   |
| `botge.local.example.json` | The deployment file operators copy                            |

## First run

1. Install the .NET SDK named in `windows/global.json`.
2. Copy `botge.local.example.json` to `botge.local.json` and set `apiBaseUrl` and
   `discordApplicationId`. Debug builds also accept plain HTTP to a local address.
3. In the Discord Developer Portal, enable **Public Client**. Leave `redirectPort` `null` for an
   ephemeral port, or pin one and register `http://127.0.0.1:<port>/callback`.
4. Open `windows/Botge.slnx` on Windows and run `Botge.App`.

## Checks

```sh
.venv/bin/botge-dev windows static
.venv/bin/botge-dev windows test
```

`windows static` runs `dotnet format --verify-no-changes` and a warnings-as-errors build.
`windows test` enforces 90% line coverage per class and 90% line and branch coverage per project. CI
on `windows-latest` also publishes unpackaged `win-x64` and `win-arm64` folders (with the Windows
App SDK self-contained). CodeQL analyzes C# with `security-and-quality` on the same schedule as the
other languages, on a Windows runner, because the WinUI compiler does not run on Ubuntu.

The guideline checklist is in `windows/AGENTS.md`. Deviations and coverage exclusions are in the
[C# baseline](https://github.com/MrewyOrg/Botge/blob/dev/.agents/references/csharp/README.md).
