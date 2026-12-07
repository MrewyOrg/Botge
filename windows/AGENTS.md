# Windows guidance

These rules add to the [root guidance](../AGENTS.md) for the WinUI app; the
[Windows guide](https://mrewyorg.github.io/Botge/development/windows/) covers setup and checks, and
the .NET analyzers enforce the rest with warnings as errors.

Every package version lives in `Directory.Packages.props`. `packages.lock.json` is committed.
`botge-dev windows static` verifies formatting and the build. On macOS that build is `Botge.Core`
only; the WinUI project needs Windows, and CI builds it.

- Logic belongs in `Botge.Core`, tested with xUnit. Pages stay thin and take the runtime plus the
  shell model.
- Tokens stay in `DpapiSecretStore`. Never log them or put them in roaming settings.
- A debug build may use plain HTTP to a local host. Release builds require HTTPS.
- Destructive actions use a confirm dialog. Server settings are a draft until Save.

## Guideline checklist

Linters cannot judge these. Each names its source in the
[C# reference index](../.agents/references/csharp/README.md).

- **Naming:** names describe roles; Booleans read as assertions (`IsSignedIn`); factories use
  `Create` or `Parse` (`csharp-fdg-naming-guidelines.md`).
- **Navigation:** the sidebar is a `NavigationView` with Emotes, Guess and Server
  (`csharp-winui-navigationview.md`).
- **Settings:** drafts stay local until Save; Discard asks first
  (`csharp-winui-guidelines-for-app-settings.md`, `csharp-winui-dialogs.md`).
- **Keyboard:** Ctrl+1–3 switch sections, Ctrl+, opens settings, Ctrl+F searches, Ctrl+R refreshes,
  Ctrl+Shift+C copies the emote name (`csharp-winui-keyboard-accessibility.md`).
- **Motion:** emote frames respect Windows Animation effects (`csharp-winui-motion.md`).
- **Accessibility:** controls have visible text; dialogs name the action
  (`csharp-winui-accessibility.md`).
- **Privacy:** request only `identify`; disclose data in `docs/WINDOWS_PRIVACY.md` and
  `docs/src/content/docs/legal/windows-privacy.md`.
