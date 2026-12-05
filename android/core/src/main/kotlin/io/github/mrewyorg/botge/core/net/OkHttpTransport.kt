package io.github.mrewyorg.botge.core.net

import kotlinx.coroutines.CoroutineDispatcher
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.runInterruptible
import okhttp3.MediaType.Companion.toMediaType
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.RequestBody.Companion.toRequestBody

/**
 * Sends requests with OkHttp on [dispatcher]; cancelling the caller interrupts the call.
 *
 * @param client The shared OkHttp client.
 * @param dispatcher Where blocking calls run; tests may pass their own.
 */
public class OkHttpTransport(
    private val client: OkHttpClient,
    private val dispatcher: CoroutineDispatcher = Dispatchers.IO,
) : HttpTransport {
    override suspend fun send(request: HttpRequest): HttpResponse =
        runInterruptible(dispatcher) {
            val body = request.body?.toRequestBody(request.contentType?.toMediaType())
            val builder = Request.Builder().url(request.url).method(request.method, body)
            request.headers.forEach { (name, value) -> builder.header(name, value) }
            client.newCall(builder.build()).execute().use { response ->
                HttpResponse(response.code, response.body.bytes())
            }
        }
}
