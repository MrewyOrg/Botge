package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.ApiError
import kotlinx.serialization.Serializable

/**
 * The border answer: six hexadecimal digits, or empty for no border.
 *
 * @property color The saved color text.
 */
@Serializable
internal data class BorderResponse(
    val color: String,
)

/**
 * The saved border, or `null` for none.
 *
 * @throws ApiError.MalformedResponse when the color is not six hexadecimal digits.
 */
internal val BorderResponse.borderColor: BorderColor?
    get() =
        if (color.isEmpty()) {
            null
        } else {
            BorderColor.parse(color) ?: throw ApiError.MalformedResponse
        }
