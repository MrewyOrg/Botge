package io.github.mrewyorg.botge.security

import android.util.AtomicFile
import io.github.mrewyorg.botge.core.auth.SecretStore
import io.github.mrewyorg.botge.core.auth.SecretStoreException
import java.io.File
import java.io.IOException
import java.security.GeneralSecurityException
import javax.crypto.Cipher
import javax.crypto.SecretKey
import javax.crypto.spec.GCMParameterSpec

/** AES in Galois/Counter Mode, which authenticates as it encrypts. */
private const val TRANSFORMATION = "AES/GCM/NoPadding"

/** The 96-bit nonce the Keystore generates for each encryption. */
private const val IV_BYTES = 12

/** The 128-bit authentication tag. */
private const val TAG_BITS = 128

/** Characters a key may not use in a file name. */
private val UNSAFE_NAME_CHARACTERS = Regex("[^A-Za-z0-9._-]")

/**
 * Keeps secrets in files encrypted with AES-GCM under a key that never leaves the Keystore.
 *
 * Files live in `noBackupFilesDir`, so backups and device transfers never carry them; a copied
 * file is useless anyway without this device's key.
 *
 * @param directory Where the encrypted files are written.
 * @param key Returns the encryption key; production uses [AndroidKeystoreKey].
 */
class KeystoreSecretStore(
    private val directory: File,
    private val key: () -> SecretKey,
) : SecretStore {
    override fun read(key: String): ByteArray? {
        val file = fileFor(key)
        if (!file.baseFile.exists()) {
            return null
        }
        return try {
            decrypt(file.readFully())
        } catch (error: IOException) {
            throw SecretStoreException("The secret file could not be read.", error)
        } catch (error: GeneralSecurityException) {
            throw SecretStoreException("The secret could not be decrypted.", error)
        }
    }

    override fun write(
        value: ByteArray,
        key: String,
    ) {
        val file = fileFor(key)
        val sealed =
            try {
                encrypt(value)
            } catch (error: GeneralSecurityException) {
                throw SecretStoreException("The secret could not be encrypted.", error)
            }
        try {
            val stream = file.startWrite()
            try {
                stream.write(sealed)
                file.finishWrite(stream)
            } catch (error: IOException) {
                file.failWrite(stream)
                throw error
            }
        } catch (error: IOException) {
            throw SecretStoreException("The secret file could not be written.", error)
        }
    }

    override fun delete(key: String) {
        val file = fileFor(key)
        file.delete()
        // AtomicFile reports nothing, and a file left behind would sign the user in again.
        if (file.baseFile.exists()) {
            throw SecretStoreException("The secret file could not be deleted.")
        }
    }

    private fun fileFor(key: String): AtomicFile {
        val name = key.replace(UNSAFE_NAME_CHARACTERS, "_")
        return AtomicFile(File(directory, "$name.secret"))
    }

    private fun encrypt(value: ByteArray): ByteArray {
        val cipher = Cipher.getInstance(TRANSFORMATION)
        cipher.init(Cipher.ENCRYPT_MODE, key())
        return cipher.iv + cipher.doFinal(value)
    }

    private fun decrypt(sealed: ByteArray): ByteArray {
        if (sealed.size <= IV_BYTES) {
            throw GeneralSecurityException("The secret file is truncated.")
        }
        val cipher = Cipher.getInstance(TRANSFORMATION)
        cipher.init(Cipher.DECRYPT_MODE, key(), GCMParameterSpec(TAG_BITS, sealed, 0, IV_BYTES))
        return cipher.doFinal(sealed, IV_BYTES, sealed.size - IV_BYTES)
    }
}
