package io.github.mrewyorg.botge.core.net

/**
 * An HTTP response with its whole body read.
 *
 * @property status The HTTP status code.
 * @property body The response body.
 */
public class HttpResponse(
    public val status: Int,
    public val body: ByteArray,
) {
    /** Whether the status is 2xx. */
    public val isSuccess: Boolean
        get() = status in HttpStatus.SUCCESS
}
