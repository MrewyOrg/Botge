# Kotlin and Android reference audit

Reviewed 2026-12-04. Each item names a rule area and how Botge enforces it. "Review" means a
reviewer checks it; everything else fails `.venv/bin/botge-dev android static`, the build, or CI.

- **Kotlin conventions: formatting, imports, trailing commas, 100 columns:** ktlint
  (`ktlint_official` through Spotless) and `.editorconfig`; detekt `MaxLineLength`.
- **Kotlin conventions: naming:** ktlint `function-naming`, `property-naming`; detekt `naming`
  rules.
- **Kotlin conventions: documentation:** detekt `UndocumentedPublicClass`,
  `UndocumentedPublicFunction` and `UndocumentedPublicProperty`; private declarations by review.
- **Kotlin conventions: idioms (immutability, expression bodies, `when`):** detekt `style` rules
  with `allRules`; Review.
- **Library authors: explicit API, binary-safe data classes:** `explicitApi()` in `core`; detekt
  `DataClassContainsFunctions`.
- **Compiler warnings:** `allWarningsAsErrors` and `extraWarnings` in both modules.
- **Compose API guidelines: `Modifier` parameter, naming, slots, state hoisting:** compose-rules for
  ktlint and detekt (`ModifierMissing`, `ModifierNaming`, `ComposableNaming`,
  `ComposableLambdaParameterNaming`, `ViewModelForwarding` and others); Review.
- **Coroutines best practices: injected dispatchers, main-safe suspend functions,
  `viewModelScope`:** Review; detekt `coroutines` rules (`GlobalCoroutineUsage`, `InjectDispatcher`,
  `SuspendFunWithFlowReturnType`).
- **Architecture recommendations: unidirectional data flow, `StateFlow` UI state, `ViewModel` per
  screen, `SavedStateHandle`:** Review.
- **Android platform correctness, accessibility, security, typography:** Android Lint, all checks,
  warnings as errors.
- **Edge-to-edge, dark theme, large screens:** Robolectric screenshot tests on phone and tablet in
  light and dark (`botge-dev android screenshots`); Review of new screenshots.
- **Advanced Protection:** `SystemAdvancedProtection`; emulator test with the mode on.
- **Tokens never in backups or logs:** `allowBackup="false"`, data extraction rules, files in
  `noBackupFilesDir`, `OAuthTokens.toString` redaction; `KeystoreSecretStore` tests.
- **Coverage:** Kover, 90% per class and module (`botge-dev android test`).
- **Dependencies:** Gradle lockfiles, OSV-Scanner audit, Dependabot.
