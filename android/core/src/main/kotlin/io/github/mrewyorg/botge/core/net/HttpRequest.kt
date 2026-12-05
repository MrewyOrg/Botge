package io.github.mrewyorg.botge.core.net

/**
 * An HTTP request, independent of the client library that sends it.
 *
 * @property url The absolute request URL.
 * @property method The HTTP method, such as `POST`.
 * @property headers Request headers by name.
 * @property body The request body, or `null` for none.
 * @property contentType The body's media type, or `null` without a body.
 */
public class HttpRequest(
    public val url: String,
    public val method: String,
    public val headers: Map<String, String> = emptyMap(),
    public val body: ByteArray? = null,
    public val contentType: String? = null,
)
