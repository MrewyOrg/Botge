# Botge for Windows

Native WinUI 3 companion for Windows 11. It signs in with Discord, browses the emote catalog and
7TV, joins Guess rooms, and edits server settings. It is not a host control app.

## First run

1. Install the [.NET 11 SDK](https://dotnet.microsoft.com/download) pinned by `windows/global.json`
   (on Windows, `winget import -i winget.json` from the repository root installs the current Windows
   tool stack). The Windows App SDK NuGet package is restored automatically.
2. Copy `botge.local.example.json` to `botge.local.json` next to the project (it is gitignored) and
   set `apiBaseUrl` and `discordApplicationId`. A debug build may use plain HTTP to a local host.
3. In the Discord Developer Portal, enable **Public Client** and register
   `discord-<APP_ID>:/authorize/callback` when leaving `redirectPort` as `null` in MSIX builds, or
   `http://127.0.0.1:<port>/callback` when setting a pinned `redirectPort` (used by both MSIX and
   unpackaged runs) or running unpackaged during development with `redirectPort` set to `null`
   (ephemeral loopback port).
4. Build and run `windows/Botge.App` on Windows 11. Publish with
   `.venv/bin/botge-dev windows publish` (add `--sign` or run `.venv/bin/botge-dev windows sign`) to
   produce `Botge-win-x64.msix` and `Botge-win-arm64.msix` packages (with the Windows App SDK
   self-contained) and a local self-signed certificate in `windows/signing/`.

`Botge.Core` and its tests build on macOS and Linux. The WinUI window does not.

## Checks

```sh
.venv/bin/botge-dev windows static
.venv/bin/botge-dev windows test
```

`windows test` fails when any class is under 90% line coverage, or any project is under 90% line and
branch coverage. On macOS and Linux it runs the core tests. The WinUI build and `Botge.App.Tests`
(`EmoteFrames`, `AppPreferences`, and `EmoteImageCache`) run on Windows, including CI.
