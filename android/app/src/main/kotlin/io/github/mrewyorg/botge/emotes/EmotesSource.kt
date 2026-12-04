package io.github.mrewyorg.botge.emotes

import io.github.mrewyorg.botge.core.discovery.DiscoveryMode

/**
 * What the emote grid shows: the server's catalog or a public 7TV ranking.
 *
 * @property mode The 7TV ranking, or `null` for the server's catalog.
 */
enum class EmotesSource(
    val mode: DiscoveryMode?,
) {
    /** The server's own emotes. */
    Server(null),

    /** This week's trending 7TV emotes. */
    Trending(DiscoveryMode.Trending),

    /** The all-time most used 7TV emotes. */
    Top(DiscoveryMode.Top),
}
