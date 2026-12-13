package io.github.mrewyorg.botge.core.net

import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineDispatcher
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.async
import kotlinx.coroutines.coroutineScope
import kotlinx.coroutines.ensureActive
import okhttp3.MediaType.Companion.toMediaType
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.RequestBody.Companion.toRequestBody
import java.io.IOException

/**
 * Sends requests with OkHttp on [dispatcher]; cancelling the caller cancels the OkHttp call.
 *
 * @param client The shared OkHttp client.
 * @param dispatcher Where blocking calls run; tests may pass their own.
 */
public class OkHttpTransport(
    private val client: OkHttpClient,
    private val dispatcher: CoroutineDispatcher = Dispatchers.IO,
) : HttpTransport {
    override suspend fun send(request: HttpRequest): HttpResponse {
        val body = request.body?.toRequestBody(request.contentType?.toMediaType())
        val builder = Request.Builder().url(request.url).method(request.method, body)
        request.headers.forEach { (name, value) -> builder.header(name, value) }
        val call = client.newCall(builder.build())
        return coroutineScope {
            val deferred =
                async(dispatcher) {
                    try {
                        call.execute().use { response ->
                            HttpResponse(response.code, response.body.bytes())
                        }
                    } catch (error: IOException) {
                        ensureActive()
                        throw error
                    }
                }
            try {
                deferred.await()
            } catch (cancelled: CancellationException) {
                call.cancel()
                throw cancelled
            }
        }
    }
}
