import org.gradle.api.tasks.testing.Test

plugins {
    alias(libs.plugins.kotlin.jvm)
    alias(libs.plugins.kotlin.serialization)
    alias(libs.plugins.android.lint)
    alias(libs.plugins.detekt)
    alias(libs.plugins.kover)
}

kotlin {
    jvmToolchain(21)
    explicitApi()
    compilerOptions {
        allWarningsAsErrors = true
        extraWarnings = true
    }
}

dependencies {
    api(libs.kotlinx.coroutines.core)
    implementation(project(":ffi"))
    implementation(libs.kotlinx.serialization.json)
    implementation(libs.okhttp)

    testImplementation(libs.jna)
    testImplementation(libs.kotlin.test)
    testImplementation(libs.kotlinx.coroutines.test)
    testImplementation(libs.okhttp.mockwebserver)
}

kover {
    reports {
        filters {
            excludes {
                // kotlinx.serialization generates these decoders; the classes they decode are measured.
                classes("*\$\$serializer")
            }
        }
        verify {
            rule("Every class keeps 90% line coverage") {
                groupBy = kotlinx.kover.gradle.plugin.dsl.GroupingEntityType.CLASS
                minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.LINE)
            }
            // Branches are not gated: kotlinx.serialization compiles decoder branches into each
            // @Serializable class, and Kover cannot tell them from hand-written ones.
            rule("The module keeps 90% line and instruction coverage") {
                minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.LINE)
                minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.INSTRUCTION)
            }
        }
    }
}

detekt {
    buildUponDefaultConfig = true
    allRules = true
    config.setFrom(rootProject.file("config/detekt/detekt.yml"))
}

lint {
    warningsAsErrors = true
    checkAllWarnings = true
    abortOnError = true
    checkTestSources = true
    lintConfig = rootProject.file("lint.xml")
}

val nativeLibDir = rootProject.file("../target/release").absolutePath

tasks.withType<Test>().configureEach {
    maxParallelForks = (Runtime.getRuntime().availableProcessors() / 2).coerceAtLeast(1)
    systemProperty("jna.library.path", nativeLibDir)
}
