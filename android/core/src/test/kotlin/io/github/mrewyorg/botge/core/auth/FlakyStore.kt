package io.github.mrewyorg.botge.core.auth

/** Keeps secrets in memory; [failsWrites] and [failsDeletes] make those calls throw. */
class FlakyStore : SecretStore {
    private val memory = MemorySecretStore()

    var failsWrites = false

    var failsDeletes = false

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

    override fun delete(key: String) {
        if (failsDeletes) {
            throw SecretStoreException("locked")
        }
        memory.delete(key)
    }
}
