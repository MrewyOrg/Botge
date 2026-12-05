package io.github.mrewyorg.botge.server

import io.github.mrewyorg.botge.core.api.ApiError
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.core.settings.EmotePolicyOptions
import io.github.mrewyorg.botge.core.settings.VoiceOptions

/**
 * The outcome of each settings request in one load.
 *
 * @property border The border color, or `null` for none.
 * @property voice The voice options, or `null` for members.
 * @property policy The emote policy, or `null` for members.
 */
internal data class LoadedSettings(
    val border: Result<BorderColor?>,
    val voice: Result<VoiceOptions?>,
    val policy: Result<EmotePolicyOptions?>,
) {
    /** Whether a request found that Discord no longer accepts the login. */
    val isSignedOut: Boolean
        get() = listOf(border, voice, policy).any { it.exceptionOrNull() is ApiError.SignedOut }
}

/**
 * Runs [operation] and captures its value or its [ApiError].
 *
 * @param T The value type.
 * @param operation An API call.
 * @return The outcome.
 */
internal suspend fun <T> attempt(operation: suspend () -> T): Result<T> =
    try {
        Result.success(operation())
    } catch (error: ApiError) {
        Result.failure(error)
    }
