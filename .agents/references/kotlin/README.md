# Kotlin and Android references: compact baseline

Reviewed 2026-12-04. This index records how Botge applies the upstream guides that ktlint, detekt
and Android Lint encode; the [audit](AUDIT.md) maps each area to the check that enforces it. Full
snapshots are ignored; source URLs, revisions and SHA-256 hashes are tracked in the
[manifest](../sources.json). From the repository root, run
`.venv/bin/botge-dev agent cache-references` if needed, or add `--check` for offline verification.
Builds and CI never fetch reference snapshots. Refresh manually after reviewing upstream changes.

## Sources

- [Kotlin coding conventions](../cache/kotlin-coding-conventions.md): [naming, formatting, idioms
  and library API rules][kotlin-conventions].
- [Compose API guidelines](../cache/compose-api-guidelines.md) and
  [Compose component API guidelines](../cache/compose-component-api-guidelines.md): naming,
  `Modifier` parameters, state hoisting and slot APIs, from `androidx/androidx`.
- Published only (developer.android.com pages change on every request, so they cannot be pinned by
  checksum): the [Android Kotlin style guide][android-style], [coroutines best
  practices][coroutines], [architecture recommendations][architecture] and [Advanced
  Protection][advanced-protection].

[kotlin-conventions]: https://kotlinlang.org/docs/coding-conventions.html
[android-style]: https://developer.android.com/kotlin/style-guide
[coroutines]: https://developer.android.com/kotlin/coroutines/coroutines-best-practices
[architecture]: https://developer.android.com/topic/architecture/recommendations
[advanced-protection]: https://developer.android.com/privacy-and-security/advanced-protection-mode

## Project facts

The Android app keeps working under Advanced Protection, Android's counterpart to Lockdown Mode: it
needs no sideloading-only features, no cleartext traffic in release builds, no JavaScript bridges
and no WebView (login uses an Auth Tab in the user's browser). `SystemAdvancedProtection` reads the
mode with `QUERY_ADVANCED_PROTECTION_MODE` on Android 16 and later, and the login screen explains
that the browser may load more slowly. `botge-dev android device` turns the mode on in the emulator
through `cmd advanced_protection` and checks that login still works.

## Botge deviations

- **Documentation at every visibility.** As in the Rust and Swift code, every declaration has KDoc,
  private ones included; detekt's `UndocumentedPublic*` rules run, and the private-only
  `DocumentationOverPrivate*` rules are off because they forbid exactly this.
- **Explicit API mode in `core`.** The Kotlin guide for library authors: every public declaration
  states `public` and its type, so detekt's `RedundantVisibilityModifier` is off.
- **One error type per validation failure.** `AppConfiguration.from` throws a separate
  `ConfigurationError` per value, mirroring the iPhone app, so `ThrowsCount` allows five.
- **Explicit parentheses for mixed conditions.** ktlint's `mixed-condition-operators` requires them,
  so `UnnecessaryParentheses` allows them for unclear precedence.
- **Descriptive test names and PascalCase composables.** Tests are exempt from
  `FunctionNameMaxLength`; `@Composable` functions are exempt from `FunctionNaming`, as both the
  Compose guidelines and ktlint's `function-naming` setting require.
- **No suppressions in Kotlin.** No `@Suppress` annotation exists; findings are fixed. The only
  `tools:ignore` is `InsecureBaseConfiguration` in the debug-only network security config, which
  allows HTTP to a developer's local Botge.

### Lint exceptions

Android Lint runs every check (`checkAllWarnings`, `checkDependencies`, test sources included) with
warnings as errors. `android/lint.xml` ignores four issues:

- `NewerVersionAvailable`: queries Maven Central on each run, so results change without code
  changes; Dependabot proposes updates.
- `GradleDependency`: flags newer Google Maven and AndroidX releases without code changes;
  Dependabot proposes updates.
- `TrulyRandom`: only affects Android 4.3 and older; the app requires Android 9.
- `InvalidPackage` (`.*jna-.*`): JNA's optional AWT bridge references desktop `java.awt.*` classes
  unused on Android; `android:app` depends on the `@aar` artifact and excludes the desktop JAR at
  runtime.

### Coverage exclusions

Kover enforces 90% line coverage per class and 90% line and instruction coverage per module. Branch
coverage is reported but not gated, because kotlinx.serialization and the Compose compiler generate
branches no test can reach. Excluded classes: generated `$$serializer` decoders, Compose's
`ComposableSingletons`, `BuildConfig` and `R`, and `AndroidKeystoreKey`, which needs the hardware
Keystore that Robolectric lacks; the emulator tests cover it.

## Provenance and licenses

Snapshots retain original bytes and notices; no upstream text was edited. Revisions are pinned:

| Publisher                      | Revision       | License    |
| ------------------------------ | -------------- | ---------- |
| JetBrains (kotlin-web-site)    | `f2a99d161c94` | Apache 2.0 |
| Android Open Source (androidx) | `ab58401298db` | Apache 2.0 |

License files: [kotlin-web-site](../cache/KOTLIN-WEB-SITE-LICENSE.txt),
[androidx](../cache/ANDROIDX-LICENSE.txt).
