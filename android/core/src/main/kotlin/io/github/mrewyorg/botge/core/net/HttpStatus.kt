package io.github.mrewyorg.botge.core.net

/** HTTP status codes and ranges used to classify responses. */
public object HttpStatus {
    /** 2xx: the request succeeded. */
    public val SUCCESS: IntRange = 200..299

    /** 4xx: the request was rejected; retrying it unchanged will not help. */
    public val CLIENT_ERROR: IntRange = 400..499

    /** HTTP 400. */
    public const val BAD_REQUEST: Int = 400

    /** HTTP 401. */
    public const val UNAUTHORIZED: Int = 401

    /** HTTP 403. */
    public const val FORBIDDEN: Int = 403

    /** HTTP 404. */
    public const val NOT_FOUND: Int = 404

    /** HTTP 429. */
    public const val TOO_MANY_REQUESTS: Int = 429

    /** HTTP 503. */
    public const val SERVICE_UNAVAILABLE: Int = 503
}
