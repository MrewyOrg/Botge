package io.github.mrewyorg.botge.core.auth

/**
 * A [SecretStore] could not read, write or delete a secret.
 *
 * @param message What failed, without the secret.
 * @param cause The underlying platform error.
 */
public class SecretStoreException(
    message: String,
    cause: Throwable? = null,
) : Exception(message, cause)
