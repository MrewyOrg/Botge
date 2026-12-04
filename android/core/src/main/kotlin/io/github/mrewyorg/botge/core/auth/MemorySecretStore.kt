package io.github.mrewyorg.botge.core.auth

import java.util.concurrent.ConcurrentHashMap

/** Keeps secrets in memory only, for tests, previews and UI tests. */
public class MemorySecretStore : SecretStore {
    private val values = ConcurrentHashMap<String, ByteArray>()

    override fun read(key: String): ByteArray? = values[key]?.copyOf()

    override fun write(
        value: ByteArray,
        key: String,
    ) {
        values[key] = value.copyOf()
    }

    override fun delete(key: String) {
        values.remove(key)
    }
}
