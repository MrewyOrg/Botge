package io.github.mrewyorg.botge.core.net

import kotlinx.coroutines.test.runTest
import mockwebserver3.MockResponse
import mockwebserver3.MockWebServer
import okhttp3.OkHttpClient
import kotlin.test.AfterTest
import kotlin.test.BeforeTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class OkHttpTransportTest {
    private val server = MockWebServer()

    @BeforeTest
    fun start() {
        server.start()
    }

    @AfterTest
    fun stop() {
        server.close()
    }

    @Test
    fun sendsMethodHeadersAndBody() =
        runTest {
            server.enqueue(
                MockResponse
                    .Builder()
                    .code(201)
                    .body("created")
                    .build(),
            )
            val transport = OkHttpTransport(OkHttpClient())

            val response =
                transport.send(
                    HttpRequest(
                        url = server.url("/guilds").toString(),
                        method = "POST",
                        headers = mapOf("Authorization" to "Bearer t"),
                        body = "{}".toByteArray(),
                        contentType = "application/json",
                    ),
                )

            val recorded = server.takeRequest()
            assertEquals("POST", recorded.method)
            assertEquals("Bearer t", recorded.headers["Authorization"])
            assertEquals("{}", recorded.body?.utf8())
            assertTrue(recorded.headers["Content-Type"].orEmpty().startsWith("application/json"))
            assertEquals(201, response.status)
            assertEquals("created", response.body.decodeToString())
            assertTrue(response.isSuccess)
        }

    @Test
    fun sendsRequestsWithoutBody() =
        runTest {
            server.enqueue(MockResponse.Builder().code(404).build())
            val transport = OkHttpTransport(OkHttpClient())

            val request = HttpRequest(url = server.url("/").toString(), method = "GET")

            val response = transport.send(request)

            assertNull(
                server
                    .takeRequest()
                    .body
                    ?.utf8()
                    ?.ifEmpty { null },
            )
            assertFalse(response.isSuccess)
        }
}
