# C# and WinUI reference audit

Reviewed 2026-12-06. Each item names a rule area and how Botge enforces it. "Review" means a
reviewer checks it; everything else fails `.venv/bin/botge-dev windows static`, the build, or CI.

- **Coding conventions: modern C# 15 preferences, formatting, `var`, primary constructors:**
  `windows/.editorconfig` (all strict `:error`) and `dotnet format --verify-no-changes`.
  `csharp-coding-conventions.md`, `csharp-runtime-coding-style.md`.
- **Naming:** analyzers in `AnalysisMode` All, plus review against `csharp-fdg-naming-guidelines.md`
  and `csharp-identifier-names.md`.
- **Public documentation:** CS1591 via `GenerateDocumentationFile`. Private members are not
  documented, matching `csharp-fdg-member.md`.
- **Exceptions:** domain exceptions carry a failure kind; CA1032 is off and recorded in the
  baseline. `csharp-fdg-exception-throwing.md`.
- **Nullable and async:** nullable enable, CA2007 in Core via `ConfigureAwait(false)`. The WinUI
  project suppresses CA2007 so handlers stay on the UI thread.
- **Compiler warnings:** `TreatWarningsAsErrors`, `AnalysisLevel` latest, `AnalysisMode` All,
  `AnalysisModeStyle` All.
- **WinUI XAML, navigation, settings, dialogs, keyboard access, motion:** Compiled `{x:Bind}`,
  concise `Grid` definitions, flattened panel borders, declarative `MicaBackdrop`, and
  `Microsoft-WinAppCLI.winapp` in VS Code; plus review against `csharp-winui-navigationview.md`,
  `csharp-winui-guidelines-for-app-settings.md`, `csharp-winui-dialogs.md`,
  `csharp-winui-keyboard-accessibility.md`, `csharp-winui-accessibility.md` and
  `csharp-winui-motion.md`. There is no UI automation in this version.
- **Tokens never in logs or roaming settings:** `OAuthTokens.ToString` returns the type name;
  `DpapiSecretStore` encrypts them for the signed-in Windows user with Windows DPAPI. Review.
- **Coverage:** Coverlet, 90% line per class and 90% line and branch per project
  (`botge-dev windows test`).
- **CodeQL generated WinUI files:** `paths-ignore` does not apply to C# manual build mode. The
  CodeQL job sets `UseArtifactsOutput` and an `ArtifactsPath` outside the source root. Generated
  WinUI output is not reported. Hand-written C# stays in the repository and is still analyzed.
- **Dependencies:** NuGet lockfiles, OSV-Scanner critical audit, Dependabot. NU1901–NU1903 are not
  build errors; NU1904 is.
