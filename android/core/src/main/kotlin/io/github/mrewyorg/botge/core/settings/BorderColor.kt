package io.github.mrewyorg.botge.core.settings

/** Hexadecimal digits in a color. */
private const val HEX_LENGTH = 6

/** The base of a color's text. */
private const val HEX_RADIX = 16

/** Largest value of one channel. */
private const val CHANNEL_MAX = 0xFF

/** How far the red channel is shifted. */
private const val RED_SHIFT = 16

/** Bits per channel. */
private const val CHANNEL_BITS = 8

/**
 * A personal emote border color, stored by Botge as six hexadecimal digits.
 *
 * @property rgb The 24-bit RGB value.
 */
public data class BorderColor(
    public val rgb: Int,
) {
    init {
        require(rgb in 0..WHITE_RGB) { "A border color has 24 bits." }
    }

    /** The red channel, from 0 to 255. */
    public val red: Int
        get() = (rgb shr RED_SHIFT) and CHANNEL_MAX

    /** The green channel, from 0 to 255. */
    public val green: Int
        get() = (rgb shr CHANNEL_BITS) and CHANNEL_MAX

    /** The blue channel, from 0 to 255. */
    public val blue: Int
        get() = rgb and CHANNEL_MAX

    /** The color as six uppercase hexadecimal digits, the form Botge saves. */
    public val hex: String
        get() = rgb.toString(HEX_RADIX).uppercase().padStart(HEX_LENGTH, '0')

    /** Parsing and the default color. */
    public companion object {
        /** The value of plain white. */
        private const val WHITE_RGB = 0xFFFFFF

        /** Plain white, the border offered before the user picks one, as in the Activity. */
        public val WHITE: BorderColor = BorderColor(WHITE_RGB)

        /**
         * Parses six hexadecimal digits, with or without a leading `#`.
         *
         * @param text The color text.
         * @return The color, or `null` when the text is not a color.
         */
        public fun parse(text: String): BorderColor? {
            val digits = text.removePrefix("#")
            val isHex = digits.all { it in '0'..'9' || it in 'a'..'f' || it in 'A'..'F' }
            return if (digits.length == HEX_LENGTH && isHex) {
                BorderColor(digits.toInt(HEX_RADIX))
            } else {
                null
            }
        }
    }
}
