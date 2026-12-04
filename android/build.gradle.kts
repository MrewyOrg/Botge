plugins {
    alias(libs.plugins.android.application) apply false
    alias(libs.plugins.android.lint) apply false
    alias(libs.plugins.kotlin.jvm) apply false
    alias(libs.plugins.kotlin.compose) apply false
    alias(libs.plugins.kotlin.serialization) apply false
    alias(libs.plugins.detekt) apply false
    alias(libs.plugins.kover) apply false
    alias(libs.plugins.roborazzi) apply false
    alias(libs.plugins.spotless)
}

// ktlint enforces the official Kotlin and Android style; `.editorconfig` holds its settings.
spotless {
    val ktlintVersion = libs.versions.ktlint.get()
    val composeRules =
        libs.compose.rules.ktlint
            .get()
            .toString()
    kotlin {
        target("*/src/**/*.kt")
        ktlint(ktlintVersion).customRuleSets(listOf(composeRules))
    }
    kotlinGradle {
        target("*.gradle.kts", "*/*.gradle.kts")
        ktlint(ktlintVersion)
    }
}

// Lock every resolved dependency so builds are reproducible and the dependency audit scans exact
// versions; `botge-dev android lock` refreshes the lockfiles. Plugins are pinned in the version
// catalog instead: Gradle resolves the plugin classpath differently when writing locks, so a
// classpath lock would fail every normal build.
allprojects {
    dependencyLocking {
        lockAllConfigurations()
    }
}
