package io.github.mrewyorg.botge.core.net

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
        return answers.removeFirst().invoke()
    }
}

/** The request body as text. */
val HttpRequest.text: String
    get() = body?.decodeToString().orEmpty()
