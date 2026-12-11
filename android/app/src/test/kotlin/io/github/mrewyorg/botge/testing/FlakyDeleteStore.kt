package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.auth.MemorySecretStore
import io.github.mrewyorg.botge.core.auth.SecretStore
import io.github.mrewyorg.botge.core.auth.SecretStoreException

/** A memory store whose deletes fail while [failsDeletes] is set, like a locked Keystore. */
class FlakyDeleteStore(
    private val inner: MemorySecretStore = MemorySecretStore(),
) : SecretStore by inner {
    /** Whether [delete] throws instead of removing the value. */
    var failsDeletes = false

    override fun delete(key: String) {
        if (failsDeletes) {
            throw SecretStoreException("The test store refuses deletes.")
        }
        inner.delete(key)
    }
}
