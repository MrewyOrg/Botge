package io.github.mrewyorg.botge.core.net

import java.io.IOException

/** Sends HTTP requests; [OkHttpTransport] is the production implementation. */
public fun interface HttpTransport {
    /**
     * Sends [request] and reads the whole response.
     *
     * @param request The request to send.
     * @return The response, whatever its status.
     * @throws IOException when the request cannot reach the server or the answer is cut off.
     */
    public suspend fun send(request: HttpRequest): HttpResponse
}
