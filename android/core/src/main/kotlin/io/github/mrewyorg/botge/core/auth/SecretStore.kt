package io.github.mrewyorg.botge.core.auth

/** Stores small secrets by key; the app's Android Keystore store is the production one. */
public interface SecretStore {
    /**
     * Returns the stored value, or `null` when the key has none.
     *
     * @param key The secret's name.
     * @return The stored bytes, or `null`.
     * @throws SecretStoreException when the store cannot be read.
     */
    public fun read(key: String): ByteArray?

    /**
     * Stores or replaces the value for [key].
     *
     * @param value The bytes to store.
     * @param key The secret's name.
     * @throws SecretStoreException when the store cannot be written.
     */
    public fun write(
        value: ByteArray,
        key: String,
    )

    /**
     * Removes the value for [key]; removing a missing key succeeds.
     *
     * @param key The secret's name.
     * @throws SecretStoreException when the store cannot be written.
     */
    public fun delete(key: String)
}
