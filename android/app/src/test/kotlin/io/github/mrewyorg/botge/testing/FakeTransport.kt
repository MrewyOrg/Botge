package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpResponse
import io.github.mrewyorg.botge.core.net.HttpTransport
import java.io.IOException

/** Answers requests from a queue and records them, for tests. */
class FakeTransport : HttpTransport {
    val requests = mutableListOf<HttpRequest>()
    private val answers = ArrayDeque<() -> HttpResponse>()

    fun respond(
        status: Int,
        body: String,
    ) {
        answers.addLast { HttpResponse(status, body.toByteArray()) }
    }

    fun fail() {
        answers.addLast { throw IOException("offline") }
    }

    override suspend fun send(request: HttpRequest): HttpResponse {
        requests += request
        return answers.removeFirstOrNull()?.invoke() ?: throw IOException("no answer queued")
    }
}
