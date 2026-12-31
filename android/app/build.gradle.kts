import java.util.Properties

plugins {
    alias(libs.plugins.android.application)
    alias(libs.plugins.kotlin.compose)
    alias(libs.plugins.detekt)
    alias(libs.plugins.kover)
    alias(libs.plugins.roborazzi)
}

/**
 * Deployment values: `android/botge.local.properties` (gitignored) first, then Gradle properties
 * such as `-Pbotge.apiBaseUrl=…`. Empty values build an app that explains what is missing.
 */
val deployment =
    Properties().apply {
        rootProject
            .file("botge.local.properties")
            .takeIf { it.isFile }
            ?.reader()
            ?.use(::load)
    }

fun deploymentValue(name: String): String =
    deployment.getProperty(name) ?: providers.gradleProperty(name).orNull.orEmpty()

val apiBaseUrl = deploymentValue("botge.apiBaseUrl")
val discordApplicationId = deploymentValue("botge.discordApplicationId")
val applicationIdValue =
    deploymentValue("botge.applicationId").ifEmpty {
        "io.github.mrewyorg.botge"
    }
val nativeLibDir: String = rootProject.file("../target/release").absolutePath

android {
    namespace = "io.github.mrewyorg.botge"
    compileSdk {
        version = release(37) { minorApiLevel = 2 }
    }

    defaultConfig {
        applicationId = applicationIdValue
        minSdk = 28
        targetSdk = 37
        versionCode = 1
        versionName = "7.6.1"
        testInstrumentationRunner = "androidx.test.runner.AndroidJUnitRunner"

        buildConfigField("String", "API_BASE_URL", "\"$apiBaseUrl\"")
        buildConfigField("String", "DISCORD_APPLICATION_ID", "\"$discordApplicationId\"")
        // The login callback scheme must be valid even before an application ID is set.
        manifestPlaceholders["discordScheme"] = "discord-${discordApplicationId.ifEmpty { "0" }}"
    }

    buildFeatures {
        buildConfig = true
        compose = true
    }

    buildTypes {
        release {
            isMinifyEnabled = true
            isShrinkResources = true
            proguardFiles(
                getDefaultProguardFile("proguard-android-optimize.txt"),
                "proguard-rules.pro",
            )
        }
    }

    testOptions {
        unitTests {
            isIncludeAndroidResources = true
            all {
                it.systemProperty("robolectric.pixelCopyRenderMode", "hardware")
                it.systemProperty("jna.library.path", nativeLibDir)
                // Robolectric keeps each SDK sandbox and screenshot bitmaps in memory; Gradle's
                // 512 MB default runs out once every screen is rendered on four devices.
                it.maxHeapSize = "2g"
            }
        }
    }

    lint {
        warningsAsErrors = true
        checkAllWarnings = true
        abortOnError = true
        checkTestSources = true
        checkDependencies = true
        lintConfig = rootProject.file("lint.xml")
    }
}

/** Copies the Android legal documents and the license into the app, as the iPhone app bundles its own. */
abstract class LegalAssets : DefaultTask() {
    @get:InputFiles
    @get:PathSensitive(PathSensitivity.NAME_ONLY)
    abstract val documents: ConfigurableFileCollection

    @get:OutputDirectory
    abstract val output: DirectoryProperty

    @TaskAction
    fun copy() {
        val legal = output.get().asFile.resolve("legal")
        legal.deleteRecursively()
        legal.mkdirs()
        documents.forEach { it.copyTo(legal.resolve(it.name)) }
    }
}

val legalAssets =
    tasks.register<LegalAssets>("legalAssets") {
        documents.from(
            rootProject.file("../docs/ANDROID_TERMS.md"),
            rootProject.file("../docs/ANDROID_PRIVACY.md"),
            rootProject.file("../LICENSE.txt"),
        )
    }

androidComponents {
    onVariants { variant ->
        variant.sources.assets?.addGeneratedSourceDirectory(legalAssets, LegalAssets::output)
    }
}

kotlin {
    jvmToolchain(21)
    compilerOptions {
        allWarningsAsErrors = true
        extraWarnings = true
    }
}

roborazzi {
    // Reviewed golden images live beside the tests; `verifyRoborazziDebug` compares against them.
    outputDir.set(file("src/test/screenshots"))
}

detekt {
    buildUponDefaultConfig = true
    allRules = true
    config.setFrom(rootProject.file("config/detekt/detekt.yml"))
}

dependencies {
    implementation(project(":core"))
    implementation(libs.jna.aar) {
        artifact {
            type = "aar"
        }
    }
    implementation(platform(libs.compose.bom))
    implementation(libs.androidx.activity.compose)
    implementation(libs.androidx.browser)
    implementation(libs.androidx.core.ktx)
    implementation(libs.androidx.lifecycle.runtime.compose)
    implementation(libs.androidx.lifecycle.viewmodel.compose)
    implementation(libs.androidx.lifecycle.viewmodel.savedstate)
    implementation(libs.coil.compose)
    implementation(libs.coil.gif)
    implementation(libs.coil.network.okhttp)
    implementation(libs.compose.material3)
    implementation(libs.compose.material3.navigation.suite)
    implementation(libs.compose.ui)
    implementation(libs.compose.ui.tooling.preview)
    implementation(libs.okhttp)
    debugImplementation(libs.compose.ui.tooling)
    debugImplementation(libs.compose.ui.test.manifest)

    testImplementation(platform(libs.compose.bom))
    testImplementation(libs.compose.ui.test.junit4)
    testImplementation(libs.jna)
    testImplementation(libs.androidx.test.junit)
    testImplementation(libs.coil.test)
    testImplementation(libs.kotlin.test)
    testImplementation(libs.kotlinx.coroutines.test)
    testImplementation(libs.kotlinx.serialization.json)
    testImplementation(libs.robolectric)
    testImplementation(libs.roborazzi)
    testImplementation(libs.roborazzi.compose)

    androidTestImplementation(platform(libs.compose.bom))
    androidTestImplementation(libs.compose.ui.test.junit4)
    androidTestImplementation(libs.androidx.test.junit)
    androidTestImplementation(libs.androidx.test.runner)
    androidTestImplementation(libs.kotlin.test)

    detektPlugins(libs.compose.rules.detekt)
}

kover {
    reports {
        filters {
            excludes {
                // Generated code: Compose's lambda holders, BuildConfig and R.
                classes("*ComposableSingletons*", "*.BuildConfig", "*.R", "*.R$*")
                // Needs the Android Keystore, which Robolectric lacks; the emulator tests cover it.
                classes("io.github.mrewyorg.botge.security.AndroidKeystoreKey")
            }
        }
        variant("debug") {
            verify {
                rule("Every class keeps 90% line coverage") {
                    groupBy = kotlinx.kover.gradle.plugin.dsl.GroupingEntityType.CLASS
                    minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.LINE)
                }
                rule("The module keeps 90% line and instruction coverage") {
                    minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.LINE)
                    minBound(90, kotlinx.kover.gradle.plugin.dsl.CoverageUnit.INSTRUCTION)
                }
            }
        }
    }
}
