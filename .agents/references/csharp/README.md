# C# and WinUI references: compact baseline

Reviewed 2026-12-06. This index records how Botge applies the upstream guides that the .NET
analyzers and `dotnet format` encode; the [audit](AUDIT.md) maps each area to the check that
enforces it. Full snapshots are ignored; source URLs, revisions and SHA-256 hashes are tracked in
the [manifest](../sources.json). From the repository root, run
`.venv/bin/botge-dev agent cache-references` if needed, or add `--check` for offline verification.
Builds and CI never fetch reference snapshots.

## Sources

### dotnet/docs

- `CSHARP-DOTNET-DOCS-LICENSE`
- `CSHARP-DOTNET-DOCS-LICENSE-CODE`
- `csharp-coding-conventions.md`
- `csharp-identifier-names.md`
- `csharp-fdg-abstract-class.md`
- `csharp-fdg-abstractions-abstract-types-and-interfaces.md`
- `csharp-fdg-arrays.md`
- `csharp-fdg-attributes.md`
- `csharp-fdg-base-classes-for-implementing-abstractions.md`
- `csharp-fdg-capitalization-conventions.md`
- `csharp-fdg-choosing-between-class-and-struct.md`
- `csharp-fdg-common-design-patterns.md`
- `csharp-fdg-constructor.md`
- `csharp-fdg-dependency-properties.md`
- `csharp-fdg-designing-for-extensibility.md`
- `csharp-fdg-dispose-pattern.md`
- `csharp-fdg-enum.md`
- `csharp-fdg-equality-operators.md`
- `csharp-fdg-event.md`
- `csharp-fdg-events-and-callbacks.md`
- `csharp-fdg-exception-throwing.md`
- `csharp-fdg-exceptions-and-performance.md`
- `csharp-fdg-exceptions.md`
- `csharp-fdg-extension-methods.md`
- `csharp-fdg-field.md`
- `csharp-fdg-general-naming-conventions.md`
- `csharp-fdg-guidelines-for-collections.md`
- `csharp-fdg-includes-not-current.md`
- `csharp-fdg-index.md`
- `csharp-fdg-interface.md`
- `csharp-fdg-member-overloading.md`
- `csharp-fdg-member.md`
- `csharp-fdg-names-of-assemblies-and-dlls.md`
- `csharp-fdg-names-of-classes-structs-and-interfaces.md`
- `csharp-fdg-names-of-namespaces.md`
- `csharp-fdg-names-of-type-members.md`
- `csharp-fdg-naming-guidelines.md`
- `csharp-fdg-naming-parameters.md`
- `csharp-fdg-naming-resources.md`
- `csharp-fdg-nested-types.md`
- `csharp-fdg-operator-overloads.md`
- `csharp-fdg-parameter-design.md`
- `csharp-fdg-property.md`
- `csharp-fdg-protected-members.md`
- `csharp-fdg-sealing.md`
- `csharp-fdg-serialization.md`
- `csharp-fdg-static-class.md`
- `csharp-fdg-struct.md`
- `csharp-fdg-system-xml-usage.md`
- `csharp-fdg-toc.yml`
- `csharp-fdg-type.md`
- `csharp-fdg-unsealed-classes.md`
- `csharp-fdg-usage-guidelines.md`
- `csharp-fdg-using-standard-exception-types.md`
- `csharp-fdg-virtual-members.md`

### dotnet/runtime

- `CSHARP-DOTNET-RUNTIME-LICENSE.TXT`
- `csharp-runtime-EventLogging.md`
- `csharp-runtime-adding-api-guidelines.md`
- `csharp-runtime-api-guidelines-README.md`
- `csharp-runtime-api-guidelines-System.Memory.md`
- `csharp-runtime-api-guidelines-nullability.md`
- `csharp-runtime-breaking-change-definitions.md`
- `csharp-runtime-breaking-change-rules.md`
- `csharp-runtime-breaking-changes.md`
- `csharp-runtime-clr-code-guide.md`
- `csharp-runtime-clr-jit-coding-conventions.md`
- `csharp-runtime-code-formatting-tools.md`
- `csharp-runtime-coding-style.md`
- `csharp-runtime-cross-platform-guidelines.md`
- `csharp-runtime-cross-platform-performance-and-eventing.md`
- `csharp-runtime-framework-design-guidelines-digest.md`
- `csharp-runtime-interop-guidelines.md`
- `csharp-runtime-libraries-packaging.md`
- `csharp-runtime-mono-code-guide.md`
- `csharp-runtime-performance-guidelines.md`
- `csharp-runtime-project-guidelines.md`
- `csharp-runtime-source-generator-guidelines.md`
- `csharp-runtime-updating-ref-source.md`
- `csharp-runtime-vectorization-guidelines.md`

### MicrosoftDocs/windows-dev-docs

- `CSHARP-WINDOWS-DOCS-LICENSE`
- `CSHARP-WINDOWS-DOCS-LICENSE-CODE`
- `csharp-winui-keyboard-accessibility.md`
- `csharp-winui-guidelines-for-app-settings.md`
- `csharp-winui-motion.md`
- `csharp-winui-accessibility.md`
- `csharp-winui-navigationview.md`
- `csharp-winui-dialogs.md`
- `csharp-winui-index.md`

## Botge deviations

- **Public XML docs only.** CS1591 documents the public API. Private members follow the Framework
  Design Guidelines and are not given XML comments. Test projects set `GenerateDocumentationFile` to
  false.
- **No Native AOT.** WinUI publishes on CoreCLR. `IsAotCompatible` is off so `System.Text.Json` may
  use reflection. `csharp-runtime-api-guidelines-README.md`.
- **English only.** CA1303 is off. There is no `.resx` catalog.
- **Core is the app library.** CA1515 is off because the public types are the app's API, not a NuGet
  package. `csharp-fdg-names-of-assemblies-and-dlls.md`.
- **Domain exceptions.** CA1032 is off. `ConfigurationException`, `LoginException` and
  `ApiException` carry a failure kind. They are not serialized. `csharp-fdg-exception-throwing.md`.
- **Nested result records.** CA1034 is off for `MatchResult`, `GameMessage` and the other nested
  records. `csharp-fdg-nested-types.md`.
- **Nullable already rejects null.** CA1062 is off. CA1054 and CA1055 are suppressed globally in
  `windows/.editorconfig` so unvalidated configuration strings and base64 payloads do not require
  `Uri` overloads.
- **JSON constructs internal DTOs.** CA1812 is off. `csharp-fdg-serialization.md`.
- **No logger.** CA1848 is off. Tokens are never written to a log.
- **Strict modern C# style.** `AnalysisModeStyle` is `All` alongside `AnalysisMode` `All` so Roslyn
  `IDE*` code-style analyzers run in CLI/CI builds just as they do in VS Code. Modern C# 15 / .NET
  11 preferences (`var`, expression-bodied members, auto-properties, primary constructors,
  `field`-backed properties, conditional expressions, explicit `_ =` discards, exhaustive switches,
  pattern matching, collection expressions, file-scoped namespaces, simple `using` statements,
  unused `using` directives, and explicit accessibility modifiers) are enforced as strict errors in
  `windows/.editorconfig`; `[*.xaml.cs]` disables `IDE0060` because XAML event handlers (`sender`,
  `args`) are wired in generated `*.g.cs` files that `dotnet format`'s design-time workspace does
  not compile, and only the listed `CA*` exceptions remain suppressed.
  `csharp-runtime-coding-style.md`.
- **Non-critical NuGet advisories.** NU1901–NU1903 do not fail the build. NU1904 does. OSV-Scanner
  blocks on critical advisories.
- **WinUI resumes on the UI thread.** `Botge.App` suppresses CA2007. Core uses
  `ConfigureAwait(false)`. `Botge.App` also suppresses CA5392 solely for the generated
  `UndockedRegFreeWinRT-AutoInitializer.cs` injected by `Microsoft.WindowsAppSDK.Foundation` (the
  app itself declares no P/Invokes).
- **Tests.** `AnalysisMode` and `AnalysisModeStyle` are `Default` and `EnforceCodeStyleInBuild` is
  false. CA1305, CA1849, CA2000, CA2007, CA2025 and CS9113 are off because test doubles and scripted
  HTTP handlers trip them.
- **CodeQL generated WinUI files.** The manual C# build compiles `*.g.cs` into `obj/`, and
  `paths-ignore` does not apply to traced compiled languages. `botge-dev ci filter-codeql-sarif`
  drops a result only when its primary location is under `obj/` or named `*.g.cs` / `*.g.i.cs`.
  Hand-written C# is uploaded unchanged.

### Coverage exclusions

Coverlet enforces 90% line coverage per class and 90% line and branch coverage per project
(`botge-dev windows test`). Compiler-generated async state machines and lambdas are folded into
their enclosing class so async business logic stays measured. Generated WinUI files (`*.g.cs`,
`*.g.i.cs`) and XAML code-behind (`*.xaml.cs`) are excluded: the pages stay thin and `dotnet test`
does not construct them. Also excluded, with the reason that they cannot run under `dotnet test`
without a side effect on the machine: `DpapiSecretStore.cs` (Windows DPAPI user secret store),
`SystemBrowser.cs` (opens the real browser), `ClientWebSocketConnector.cs` (opens a network socket),
`GuessNotifier.cs` (posts Windows app notifications), `Program.cs` (single-instance WinUI activation
entry point), `WindowsHello.cs` (shows the Windows Hello prompt) and `AppHost.cs` (composes the
window and WinUI bitmap helpers). The login flow they call lives in `LoginCoordinator`, while
`AppPreferences` and `EmoteImageCache` are pure managed services, so all of them stay inside the
gate. `EmoteFrames`, `AppPreferences`, and `EmoteImageCache` are tested on Windows.

## Provenance and licenses

Snapshots retain original bytes and notices; no upstream text was edited.

| Publisher                      | Revision                                   | License         |
| ------------------------------ | ------------------------------------------ | --------------- |
| .NET docs                      | `657306b1f59a35e9bcf1d7905bd9ee02174075b6` | CC-BY-4.0 / MIT |
| .NET runtime                   | `6d574553e558082e62acb45eec182efb57f44762` | MIT             |
| MicrosoftDocs/windows-dev-docs | `a3812316d9d6678be4e526ffb4b1c4f3958d956d` | CC-BY-4.0 / MIT |
