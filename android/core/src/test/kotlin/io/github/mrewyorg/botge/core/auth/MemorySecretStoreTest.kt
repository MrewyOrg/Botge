package io.github.mrewyorg.botge.core.auth

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertNull

class MemorySecretStoreTest {
    @Test
    fun storesCopies() {
        val store = MemorySecretStore()
        val value = byteArrayOf(1, 2)

        store.write(value, "k")
        value[0] = 9

        assertContentEquals(byteArrayOf(1, 2), store.read("k"))
        store.delete("k")
        store.delete("k")
        assertNull(store.read("k"))
    }
}
