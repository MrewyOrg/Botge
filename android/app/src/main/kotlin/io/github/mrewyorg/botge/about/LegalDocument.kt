package io.github.mrewyorg.botge.about

import androidx.annotation.StringRes
import io.github.mrewyorg.botge.R

/**
 * A document bundled in the app's assets, copied from the repository at build time.
 *
 * @property asset The asset path.
 * @property title The screen title.
 */
enum class LegalDocument(
    val asset: String,
    @param:StringRes val title: Int,
) {
    /** The Android app's Terms of Service. */
    Terms("legal/ANDROID_TERMS.md", R.string.about_terms),

    /** The Android app's Privacy Policy. */
    Privacy("legal/ANDROID_PRIVACY.md", R.string.about_privacy),

    /** Botge's MIT license. */
    License("legal/LICENSE.txt", R.string.about_license),
}
