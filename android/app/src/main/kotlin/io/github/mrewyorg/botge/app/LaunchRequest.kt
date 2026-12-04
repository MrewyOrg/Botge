package io.github.mrewyorg.botge.app

/**
 * Where an app shortcut or notification asks the app to open.
 *
 * @property action The intent action that carries it.
 */
enum class LaunchRequest(
    val action: String,
) {
    /** The Emotes tab with the search field focused. */
    SearchEmotes("io.github.mrewyorg.botge.action.SEARCH_EMOTES"),

    /** The Guess tab. */
    OpenGuess("io.github.mrewyorg.botge.action.OPEN_GUESS"),
    ;

    /** Finding a request by its intent action. */
    companion object {
        /**
         * The request an intent action carries.
         *
         * @param action The intent action.
         * @return The request, or `null` for other actions.
         */
        fun from(action: String?): LaunchRequest? = entries.firstOrNull { it.action == action }
    }
}
