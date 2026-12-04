package io.github.mrewyorg.botge.servers

import androidx.compose.runtime.Composable
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.ApiError

/** The sentence to show for this error; Botge's own explanation when it sent one. */
val ApiError.userMessage: String
    @Composable
    get() =
        when (this) {
            ApiError.MalformedResponse -> stringResource(R.string.api_error_malformed)
            ApiError.Network -> stringResource(R.string.api_error_network)
            ApiError.SignedOut -> stringResource(R.string.api_error_signed_out)
            is ApiError.Busy -> explanation.orGeneric()
            is ApiError.NotFound -> explanation.orGeneric()
            is ApiError.PermissionDenied -> explanation.orGeneric()
            is ApiError.Rejected -> explanation.orGeneric()
            is ApiError.Unavailable -> explanation.orGeneric()
        }

@Composable
private fun String.orGeneric(): String = ifEmpty { stringResource(R.string.api_error_generic) }
