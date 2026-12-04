package io.github.mrewyorg.botge.core.discovery

/**
 * A public 7TV ranking the discovery browser shows.
 *
 * @property sortKey The 7TV GraphQL sort key.
 */
public enum class DiscoveryMode(
    internal val sortKey: String,
) {
    /** This week's trending emotes. */
    Trending("TRENDING_WEEKLY"),

    /** All-time most used emotes. */
    Top("TOP_ALL_TIME"),
}
