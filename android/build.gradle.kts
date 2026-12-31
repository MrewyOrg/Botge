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

// ktlint enforces the official Kotlin and Android style; the repository's `.editorconfig` holds its
// settings.
spotless {
    val ktlintVersion = libs.versions.ktlint.get()
    val editorConfig = rootProject.file("../.editorconfig")
    val composeRules =
        libs.compose.rules.ktlint
            .get()
            .toString()
    kotlin {
        target("*/src/**/*.kt")
        targetExclude("ffi/src/**/*.kt")
        ktlint(ktlintVersion).setEditorConfigPath(editorConfig).customRuleSets(listOf(composeRules))
    }
    kotlinGradle {
        target("*.gradle.kts", "*/*.gradle.kts")
        ktlint(ktlintVersion).setEditorConfigPath(editorConfig)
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

// Android Lint's tool classpath pins Bouncy Castle, Guava, Commons Lang and HttpClient releases with
// published advisories. Lint never ships in the app, but the dependency audit scans it too, so the
// tool runs on current releases instead.
val lintToolUpgrades =
    with(libs) {
        listOf(
            lint.tool.bcpkix,
            lint.tool.bcprov,
            lint.tool.bcutil,
            lint.tool.commons.lang3,
            lint.tool.guava,
            lint.tool.httpclient,
        ).map { it.get().toString() }
    }

subprojects {
    configurations.matching { it.name == "androidLintTool" }.configureEach {
        resolutionStrategy.force(lintToolUpgrades)
    }
}
