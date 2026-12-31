---
title: Windows App (WinUI 3)
description: .NET 11 setup, Discord PKCE login, emote and 7TV clients, and the Windows checks.
sidebar:
  order: 6
---

The Windows app targets Windows 11 (build 22621) and talks to a single Botge deployment over
`/app/v1` when `BOTGE_APP_API=true`. It is native C# with WinUI 3. `Botge.Core` has no Windows SDK
dependency, so its tests run on macOS and Linux. The window builds on Windows.

## Layout

| Path                       | Contents                                                      |
| -------------------------- | ------------------------------------------------------------- |
| `Botge.Core/`              | Configuration, PKCE, API, 7TV, compose, snapshot cache, Guess |
| `Botge.Core/Generated/`    | Gitignored UniFFI C# bindings (`client build-uniffi`)         |
| `Botge.Core.Tests/`        | xUnit tests with a scripted handler and loopback              |
| `Botge.App/`               | WinUI pages, DPAPI token store, preferences, image cache      |
| `Botge.App.Tests/`         | SkiaSharp frame, preference, and cache tests; run on Windows  |
| `Directory.Packages.props` | Every NuGet version                                           |
| `packages.lock.json`       | Locked dependency versions, one per project                   |
| `botge.local.example.json` | The deployment file operators copy                            |

## First run

1. Install the .NET SDK named in `windows/global.json`. On Windows, `winget import -i winget.json`
   from the repository root installs the SDK alongside the other Windows developer tools; restart VS
   Code afterwards so `dotnet` is visible on `PATH`.
2. Copy `botge.local.example.json` to `botge.local.json` and set `apiBaseUrl` and
   `discordApplicationId`. Debug builds also accept plain HTTP to a local address.
3. In the Discord Developer Portal, enable **Public Client**. Register
   `discord-<APP_ID>:/authorize/callback` when leaving `redirectPort` as `null` in MSIX builds
   (matching the iOS and Android apps), or `http://127.0.0.1:<port>/callback` when setting a pinned
   `redirectPort` (used by both MSIX and unpackaged runs) or running unpackaged with `redirectPort`
   set to `null` (ephemeral loopback port). Keep `https://127.0.0.1` first in the redirect list, or
   the Activity cannot authorize (see
   [redirect order](/Botge/development/activity/#discord-oauth2-redirects)).
4. Open `windows/Botge.slnx` on Windows in Visual Studio 2026 or VS Code (with C# Dev Kit and the
   Windows App Development CLI) and run `Botge.App`, or build and self-sign MSIX installers with
   `.venv\Scripts\botge-dev.exe windows publish --sign`.

## Checks

```sh
.venv/bin/botge-dev windows static # Windows: .venv\Scripts\botge-dev.exe windows static
.venv/bin/botge-dev windows test   # Windows: .venv\Scripts\botge-dev.exe windows test
```

`windows static` runs `dotnet format --verify-no-changes` and a warnings-as-errors build under
strict C# 15 rules (`AnalysisMode=All`, `AnalysisModeStyle=All` in `Directory.Build.props`).
`windows test` enforces 90% line coverage per class and 90% line and branch coverage per project.
`botge-dev windows publish` automatically stamps `<Version>` from `Directory.Build.props` into
`Package.appxmanifest`, and CI on `windows-latest` packages `Botge-win-x64.msix` and
`Botge-win-arm64.msix` (with the Windows App SDK self-contained). CodeQL analyzes C# with
`security-and-quality` on the same schedule as the other languages, on a Windows runner, because the
WinUI compiler does not run on Ubuntu. `paths-ignore` does not apply to that manual build, so the
CodeQL job sets `UseArtifactsOutput` and writes generated WinUI output outside the source root.
CodeQL still extracts those files for type resolution and omits results from outside the repository.

The guideline checklist is in `windows/AGENTS.md`. Deviations and coverage exclusions are in the
[C# baseline](https://github.com/MrewyOrg/Botge/blob/dev/.agents/references/csharp/README.md).
