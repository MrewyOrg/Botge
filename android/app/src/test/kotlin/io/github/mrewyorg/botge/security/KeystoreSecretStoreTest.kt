package io.github.mrewyorg.botge.security

import androidx.test.ext.junit.runners.AndroidJUnit4
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import org.junit.Rule
import org.junit.Test
import org.junit.rules.TemporaryFolder
import org.junit.runner.RunWith
import java.io.File
import javax.crypto.KeyGenerator
import kotlin.test.assertContentEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull

@RunWith(AndroidJUnit4::class)
class KeystoreSecretStoreTest {
    @get:Rule
    val folder = TemporaryFolder()

    private val key = KeyGenerator.getInstance("AES").apply { init(256) }.generateKey()

    private fun store(directory: File = folder.root) = KeystoreSecretStore(directory) { key }

    @Test
    fun roundTripsEncryptedValues() {
        val store = store()

        store.write("secret token".toByteArray(), "discord.tokens")

        assertContentEquals("secret token".toByteArray(), store.read("discord.tokens"))
        val file = File(folder.root, "discord.tokens.secret")
        assertFalse("secret token" in file.readBytes().decodeToString(), "the file is encrypted")
        store.delete("discord.tokens")
        assertNull(store.read("discord.tokens"))
    }

    @Test
    fun keysBecomeSafeFileNames() {
        store().write(byteArrayOf(1), "../a b")

        assertContentEquals(byteArrayOf(1), store().read("../a b"))
        assertFalse(File(folder.root.parentFile, "a b.secret").exists())
    }

    @Test
    fun rejectsTamperedAndTruncatedFiles() {
        val store = store()
        store.write("value".toByteArray(), "k")
        val file = File(folder.root, "k.secret")
        val bytes = file.readBytes()
        bytes[bytes.size - 1] = (bytes.last() + 1).toByte()
        file.writeBytes(bytes)

        assertFailsWith<SecretStoreException> { store.read("k") }

        file.writeBytes(ByteArray(4))
        assertFailsWith<SecretStoreException> { store.read("k") }
    }

    @Test
    fun reportsUnreadableAndUnwritableFiles() {
        val blocked = File(folder.root, "blocked").apply { writeText("not a directory") }

        assertFailsWith<SecretStoreException> { store(blocked).write(byteArrayOf(1), "k") }

        File(folder.root, "dir.secret").mkdirs()
        assertFailsWith<SecretStoreException> { store().read("dir") }
    }

    @Test
    fun reportsFilesThatCannotBeDeleted() {
        val store = store()
        store.delete("missing")
        File(folder.root, "stuck.secret").apply { mkdirs() }.resolve("child").writeText("x")

        assertFailsWith<SecretStoreException> { store.delete("stuck") }
    }

    @Test
    fun reportsKeyFailures() {
        val broken =
            KeystoreSecretStore(folder.root) { throw java.security.KeyStoreException("locked") }

        assertFailsWith<SecretStoreException> { broken.write(byteArrayOf(1), "k") }
    }
}
