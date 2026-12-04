package io.github.mrewyorg.botge.core.auth

/** Keeps secrets in memory and refuses writes while [failsWrites] is set. */
class FlakyStore : SecretStore {
    private val memory = MemorySecretStore()

    var failsWrites = false

    override fun read(key: String): ByteArray? = memory.read(key)

    override fun write(
        value: ByteArray,
        key: String,
    ) {
        if (failsWrites) {
            throw SecretStoreException("full")
        }
        memory.write(value, key)
    }

    override fun delete(key: String) = memory.delete(key)
}
