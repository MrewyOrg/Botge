package io.github.mrewyorg.botge.core.config

/**
 * Thrown when the deployment values cannot be used.
 *
 * @property error What is wrong with the values.
 */
public class InvalidConfigurationException(
    public val error: ConfigurationError,
) : Exception(error.name)
