package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.core.net.HttpRequest
import io.github.mrewyorg.botge.core.net.HttpResponse
import io.github.mrewyorg.botge.core.net.HttpTransport
import java.io.IOException

/**
 * Answers requests and records them, for tests.
 *
 * Routed answers match requests by URL ending and, optionally, body text; each route answers from
 * its own queue and repeats its last answer. Other requests take answers in order.
 */
class FakeTransport : HttpTransport {
    val requests = mutableListOf<HttpRequest>()
    private val answers = ArrayDeque<() -> HttpResponse>()
    private val routes = mutableListOf<Route>()

    fun respond(
        status: Int,
        body: String,
    ) {
        answers.addLast { HttpResponse(status, body.toByteArray()) }
    }

    fun fail() {
        answers.addLast { throw IOException("offline") }
    }

    /** Answers requests to URLs ending in [path] whose body contains [bodyText]. */
    fun route(
        path: String,
        status: Int,
        body: String,
        bodyText: String = "",
    ) {
        route(path, bodyText) { HttpResponse(status, body.toByteArray()) }
    }

    /** Makes matching requests fail as if offline. */
    fun routeFailure(
        path: String,
        bodyText: String = "",
    ) {
        route(path, bodyText) { throw IOException("offline") }
    }

    /** The requests sent to URLs ending in [path]. */
    fun sent(path: String): List<HttpRequest> = requests.filter { it.url.endsWith(path) }

    private fun route(
        path: String,
        bodyText: String,
        answer: () -> HttpResponse,
    ) {
        val existing = routes.firstOrNull { it.path == path && it.bodyText == bodyText }
        val route = existing ?: Route(path, bodyText).also { routes.add(0, it) }
        route.answers.addLast(answer)
    }

    override suspend fun send(request: HttpRequest): HttpResponse {
        requests += request
        val text = request.body?.decodeToString().orEmpty()
        val route = routes.firstOrNull { request.url.endsWith(it.path) && it.bodyText in text }
        val answer =
            if (route != null) {
                if (route.answers.size > 1) route.answers.removeFirst() else route.answers.first()
            } else {
                answers.removeFirstOrNull()
            }
        return answer?.invoke() ?: throw IOException("no answer queued")
    }

    private class Route(
        val path: String,
        val bodyText: String,
    ) {
        val answers = ArrayDeque<() -> HttpResponse>()
    }
}
