package io.github.mrewyorg.botge.app

import androidx.core.graphics.createBitmap
import androidx.test.core.app.ApplicationProvider
import androidx.test.ext.junit.runners.AndroidJUnit4
import coil3.SingletonImageLoader
import coil3.asImage
import coil3.gif.AnimatedImageDecoder
import coil3.memory.MemoryCache
import coil3.request.ImageRequest
import io.github.mrewyorg.botge.BuildConfig
import io.github.mrewyorg.botge.core.config.AppConfiguration
import io.github.mrewyorg.botge.core.config.ConfigurationError
import io.github.mrewyorg.botge.core.config.InvalidConfigurationException
import io.github.mrewyorg.botge.testing.APPLICATION_ID
import io.github.mrewyorg.botge.testing.resetFakeEmoteImages
import kotlinx.coroutines.runBlocking
import org.junit.After
import org.junit.Test
import org.junit.runner.RunWith
import java.io.IOException
import java.net.InetAddress
import java.net.ServerSocket
import java.net.Socket
import java.util.Base64
import kotlin.concurrent.thread
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(AndroidJUnit4::class)
class DefaultAppContainerTest {
    private val application: BotgeApplication = ApplicationProvider.getApplicationContext()

    @After
    fun restoreImageLoader() {
        resetFakeEmoteImages()
    }

    @Test
    fun applicationRegistersAnimatedDecoder() {
        resetFakeEmoteImages()
        val loader = SingletonImageLoader.get(application)
        assertTrue(
            loader.components.decoderFactories.any { it is AnimatedImageDecoder.Factory },
        )
    }

    @Test
    fun buildsServicesFromValidValues() {
        val container =
            DefaultAppContainer(application, "https://botge.test/app/v1", APPLICATION_ID, false)

        val setup = assertIs<AppSetup.Ready>(container.setup)
        assertEquals("discord-$APPLICATION_ID", setup.oauth.callbackScheme)
        assertFalse(setup.session.isSignedIn.value)
        assertFalse(container.advancedProtection.isEnabled.value)
        assertEquals(null, container.loginCallbacks.latest.value)
    }

    @Test
    fun reportsMissingValues() {
        val container = DefaultAppContainer(application, "", "", true)

        assertEquals(AppSetup.Unconfigured(ConfigurationError.MissingApiBaseUrl), container.setup)
    }

    @Test
    fun buildsFromTheCompiledValues() {
        val expected =
            try {
                AppConfiguration.from(
                    BuildConfig.API_BASE_URL,
                    BuildConfig.DISCORD_APPLICATION_ID,
                    BuildConfig.DEBUG,
                )
                null
            } catch (error: InvalidConfigurationException) {
                AppSetup.Unconfigured(error.error)
            }

        val setup = application.container.setup
        if (expected == null) {
            assertIs<AppSetup.Ready>(setup)
        } else {
            assertEquals(expected, setup)
        }
    }

    @Test
    fun imagesLoadThroughTheContainerHttpClient() {
        val container =
            DefaultAppContainer(application, "https://botge.test/app/v1", APPLICATION_ID, false)
        application.containerOverride = container
        try {
            ImageServer().use { server ->
                val loader = application.newImageLoader(application)
                val request = ImageRequest.Builder(application).data(server.url).build()

                // Robolectric's legacy graphics cannot decode it, so only the download counts.
                runBlocking { loader.execute(request) }

                assertEquals(1, server.requests)
                // The connection went back to the container's pool, not to another client's.
                assertEquals(1, container.httpClient.connectionPool.connectionCount())
            }
        } finally {
            application.containerOverride = null
        }
    }

    @Test
    fun clearCachesEmptiesTheImageCaches() {
        val container =
            DefaultAppContainer(application, "https://botge.test/app/v1", APPLICATION_ID, false)
        val images = SingletonImageLoader.get(application)
        val memory = checkNotNull(images.memoryCache)
        val disk = checkNotNull(images.diskCache)
        val bitmap = createBitmap(1, 1)
        memory[MemoryCache.Key("emote")] = MemoryCache.Value(bitmap.asImage())
        checkNotNull(disk.openEditor("emote")).apply {
            disk.fileSystem.write(data) { writeUtf8("emote") }
            commit()
        }

        runBlocking { container.clearCaches() }

        assertEquals(0L, memory.size)
        assertEquals(0L, disk.size)
    }

    /** Serves one 1×1 PNG over a kept-alive HTTP/1.1 connection on a local port. */
    private class ImageServer : AutoCloseable {
        private val socket = ServerSocket(0, 1, InetAddress.getLoopbackAddress())
        private val worker = thread(isDaemon = true) { serve() }

        @Volatile
        private var connection: Socket? = null

        val url = "http://127.0.0.1:${socket.localPort}/emote.png"

        /** Requests served so far. */
        @Volatile
        var requests = 0
            private set

        private fun serve() {
            try {
                socket.accept().use { connection ->
                    this.connection = connection
                    val input = connection.getInputStream().bufferedReader()
                    while (input.readLine().orEmpty().isNotEmpty()) {
                        // Reads the request line and headers up to the blank line.
                    }
                    requests++
                    val header =
                        listOf(
                            "HTTP/1.1 200 OK",
                            "Content-Type: image/png",
                            "Content-Length: ${PNG.size}",
                            "",
                            "",
                        ).joinToString(CRLF)
                    connection.getOutputStream().apply {
                        write(header.toByteArray())
                        write(PNG)
                        flush()
                    }
                    // Keeps the connection open, so the client can pool it.
                    input.read()
                }
            } catch (_: IOException) {
                // The test closed the server.
            }
        }

        override fun close() {
            socket.close()
            connection?.close()
            worker.join(JOIN_MILLIS)
        }

        private companion object {
            const val JOIN_MILLIS = 5_000L

            /** HTTP's line ending. */
            const val CRLF = "\r\n"

            val PNG: ByteArray =
                Base64.getDecoder().decode(
                    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mP8z8BQDwAEhQ" +
                        "GAhKmMIQAAAABJRU5ErkJggg==",
                )
        }
    }
}
