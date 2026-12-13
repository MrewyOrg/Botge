package io.github.mrewyorg.botge.core.net

import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.cancelAndJoin
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.test.runTest
import kotlinx.coroutines.withTimeout
import mockwebserver3.Dispatcher
import mockwebserver3.MockResponse
import mockwebserver3.MockWebServer
import mockwebserver3.RecordedRequest
import okhttp3.OkHttpClient
import java.io.IOException
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import kotlin.test.AfterTest
import kotlin.test.BeforeTest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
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

    @Test
    fun sendsMultipleHeadersAndHandlesEmptyNoContentResponse() =
        runTest {
            server.enqueue(MockResponse.Builder().code(204).build())
            val transport = OkHttpTransport(OkHttpClient())

            val response =
                transport.send(
                    HttpRequest(
                        url = server.url("/empty").toString(),
                        method = "GET",
                        headers = mapOf("Accept" to "application/json", "X-Trace" to "42"),
                    ),
                )

            val recorded = server.takeRequest()
            assertEquals("application/json", recorded.headers["Accept"])
            assertEquals("42", recorded.headers["X-Trace"])
            assertEquals(204, response.status)
            assertTrue(response.body.isEmpty())
            assertTrue(response.isSuccess)
        }

    @Test
    fun cancelsInFlightRequestWhenCallerCancels() {
        val started = CompletableDeferred<Unit>()
        val release = CountDownLatch(1)
        server.dispatcher =
            object : Dispatcher() {
                override fun dispatch(request: RecordedRequest): MockResponse {
                    started.complete(Unit)
                    release.await(WAIT_SECONDS, TimeUnit.SECONDS)
                    return MockResponse.Builder().code(200).build()
                }
            }
        val transport = OkHttpTransport(OkHttpClient())
        var caught: CancellationException? = null
        try {
            runBlocking {
                withTimeout(CANCEL_TIMEOUT_MILLIS) {
                    val job =
                        launch(Dispatchers.IO) {
                            try {
                                val url = server.url("/slow").toString()
                                transport.send(HttpRequest(url, "GET"))
                            } catch (cancelled: CancellationException) {
                                caught = cancelled
                                throw cancelled
                            }
                        }
                    started.await()
                    job.cancelAndJoin()
                }
            }
        } finally {
            release.countDown()
        }
        assertTrue(caught != null)
    }

    @Test
    fun propagatesNetworkIoFailure() =
        runTest {
            val url = server.url("/down").toString()
            server.close()
            val transport = OkHttpTransport(OkHttpClient())

            assertFailsWith<IOException> {
                transport.send(HttpRequest(url, "GET"))
            }
        }

    private companion object {
        const val CANCEL_TIMEOUT_MILLIS = 2_000L
        const val WAIT_SECONDS = 10L
    }
}
