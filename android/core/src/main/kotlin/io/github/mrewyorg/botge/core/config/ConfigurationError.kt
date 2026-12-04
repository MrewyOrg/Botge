package io.github.mrewyorg.botge.core.config

/** Why the deployment values compiled into the app cannot be used. */
public enum class ConfigurationError {
    /** No API base URL was set. */
    MissingApiBaseUrl,

    /** The API base URL is not HTTPS, or plain HTTP to a non-local host. */
    InvalidApiBaseUrl,

    /** No Discord application ID was set. */
    MissingApplicationId,

    /** The Discord application ID is not a snowflake. */
    InvalidApplicationId,
}
