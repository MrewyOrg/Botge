# Android guidance

These rules add to the [root guidance](../AGENTS.md) for the Kotlin app; the
[Android guide](https://mrewyorg.github.io/Botge/development/android/) covers setup and checks, and
ktlint, detekt and Android Lint enforce the rest with warnings as errors. `android static` runs
detekt's source-only `detekt` task, so rules that need type resolution do not run yet.

Every library and plugin version lives in `gradle/libs.versions.toml`; run
`.venv/bin/botge-dev android lock` after changing one, so the lockfiles match. SDK levels live in
`app/build.gradle.kts`, `app/src/test/resources/robolectric.properties` and the emulator image in
`.github/workflows/_ci-android.yml`.

- Logic belongs in `core` (plain Kotlin, explicit API mode) or a `ViewModel`, tested on the JVM or
  Robolectric; composables stay thin and take state and callbacks.
- The app must work under Advanced Protection: no WebView, no cleartext traffic in release builds,
  no dynamic code loading.
- Tokens stay in `KeystoreSecretStore`; never log them or put them in backups or
  `SharedPreferences`.
- A UI change re-records screenshots with `.venv/bin/botge-dev android screenshots --record`; look
  at every changed image (phone and tablet, light and dark) before committing it.
- Prefer platform and Material behavior to custom code: system back, edge-to-edge, dynamic color,
  and destructive actions confirmed in a dialog.

## Guideline checklist

Linters cannot judge these. Each names its source in the
[Kotlin reference index](../.agents/references/kotlin/README.md).

- **Naming:** names describe roles; Booleans read as assertions (`isSignedIn`); factories use `from`
  or `random` (Kotlin coding conventions: naming rules).
- **Compose:** every screen-level composable takes a `modifier` and hoists its state; previews and
  tests drive the stateless screen (Compose API guidelines).
- **Coroutines:** `viewModelScope` for UI work, suspend functions are main-safe, blocking I/O runs
  on an injected dispatcher (coroutines best practices).
- **State:** one immutable `UiState` per screen exposed as `StateFlow`; events go up as callbacks
  (architecture recommendations).
- **Accessibility:** every icon has a content description or is decorative, touch targets are at
  least 48dp, and text scales; error text is a live region.
- **Privacy:** request only `identify`; disclose data in `docs/ANDROID_PRIVACY.md`.
