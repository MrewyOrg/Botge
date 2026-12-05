package io.github.mrewyorg.botge.guess

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.keyframes
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.imePadding
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.offset
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.text.KeyboardActions
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material3.FilledIconButton
import androidx.compose.material3.Icon
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.platform.LocalWindowInfo
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.input.ImeAction
import androidx.compose.ui.text.input.KeyboardCapitalization
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.ui.Metrics
import kotlin.math.roundToInt

/** Narrowest window, in dp, where the field takes focus by itself; phones keep it down. */
private const val AUTO_FOCUS_WIDTH = 600

/** How far the field moves when it shakes after a wrong guess. */
private val shakeDistance = 8.dp

/** How long each swing of the shake takes, in milliseconds. */
private const val SHAKE_STEP = 60

/** How long the whole shake takes: four swings. */
private const val SHAKE_MILLIS = SHAKE_STEP * 4

/**
 * The guess field, kept on screen for the whole match so the keyboard stays up between rounds.
 *
 * On wide windows, usually with a hardware keyboard, each round and each wrong guess puts the
 * cursor back in the field. Phones keep the keyboard down until the player taps the field, so it
 * does not cover the round, as on iPhone.
 *
 * @param state What the Guess tab shows.
 * @param onGuessChange Updates the typed guess.
 * @param onSubmit Sends the typed guess.
 * @param modifier Modifier for the bar.
 * @param onShake Records that the field shook for the latest wrong guess, so it shakes once.
 */
@Composable
fun GuessInputBar(
    state: GuessUiState,
    onGuessChange: (String) -> Unit,
    onSubmit: () -> Unit,
    modifier: Modifier = Modifier,
    onShake: () -> Unit = {},
) {
    val focus = remember { FocusRequester() }
    val windowPixels = LocalWindowInfo.current.containerSize.width
    val windowWidth = with(LocalDensity.current) { windowPixels.toDp() }
    val autoFocuses = windowWidth >= AUTO_FOCUS_WIDTH.dp
    LaunchedEffect(state.game?.round, state.isGuessing, autoFocuses) {
        if (autoFocuses && state.isGuessing) {
            focus.requestFocus()
        }
    }
    val shake =
        rememberShake(state.wrongGuesses, state.hasNewWrongGuess, onShake) {
            if (autoFocuses) focus.requestFocus()
        }
    val canSend = state.isGuessing && state.guess.isNotBlank()
    Surface(tonalElevation = 3.dp, modifier = modifier.fillMaxWidth()) {
        Box(contentAlignment = Alignment.Center) {
            GuessRow(state, canSend, shake, focus, onGuessChange, onSubmit)
        }
    }
}

/**
 * The field and Send button, a readable width on tablets.
 *
 * @param state What the Guess tab shows.
 * @param canSend Whether Send is enabled.
 * @param shake The shake offset in pixels.
 * @param focus Focuses the field.
 * @param onGuessChange Updates the typed guess.
 * @param onSubmit Sends the typed guess.
 */
@Composable
private fun GuessRow(
    state: GuessUiState,
    canSend: Boolean,
    shake: Animatable<Float, *>,
    focus: FocusRequester,
    onGuessChange: (String) -> Unit,
    onSubmit: () -> Unit,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        modifier =
            readable
                .fillMaxWidth()
                .navigationBarsPadding()
                .imePadding()
                .padding(horizontal = Metrics.spacing, vertical = Metrics.tightSpacing)
                .offset { IntOffset(shake.value.roundToInt(), 0) },
    ) {
        OutlinedTextField(
            value = state.guess,
            onValueChange = onGuessChange,
            placeholder = { Text(stringResource(R.string.guess_field)) },
            singleLine = true,
            keyboardOptions =
                KeyboardOptions(
                    capitalization = KeyboardCapitalization.None,
                    autoCorrectEnabled = false,
                    imeAction = ImeAction.Send,
                ),
            // Sending keeps the keyboard up for the next guess.
            keyboardActions = KeyboardActions(onSend = { onSubmit() }),
            modifier = Modifier.weight(1f).focusRequester(focus).testTag("guess.field"),
        )
        FilledIconButton(
            onClick = onSubmit,
            enabled = canSend,
            modifier = Modifier.testTag("guess.send"),
        ) {
            Icon(
                painterResource(R.drawable.ic_send),
                contentDescription = stringResource(R.string.guess_send),
            )
        }
    }
}

/** Keeps the field a readable width on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

/**
 * Shakes the field and plays a haptic once for each wrong guess. A guess the screen already showed
 * does not shake again after a rotation or a return to the tab.
 *
 * @param wrongGuesses Counts wrong guesses.
 * @param isNew Whether the latest wrong guess has not been shown yet.
 * @param onShake Records that the field shook for the latest wrong guess.
 * @param onWrong Runs after each wrong guess, before the shake.
 * @return The horizontal offset in pixels.
 */
@Composable
private fun rememberShake(
    wrongGuesses: Int,
    isNew: Boolean,
    onShake: () -> Unit,
    onWrong: () -> Unit,
): Animatable<Float, *> {
    val shake = remember { Animatable(0f) }
    val recordShake by rememberUpdatedState(onShake)
    val wrong by rememberUpdatedState(onWrong)
    val haptics = LocalHapticFeedback.current
    val distance = with(LocalDensity.current) { shakeDistance.toPx() }
    LaunchedEffect(wrongGuesses) {
        if (isNew) {
            recordShake()
            haptics.performHapticFeedback(HapticFeedbackType.Reject)
            wrong()
            shake.animateTo(
                0f,
                keyframes {
                    durationMillis = SHAKE_MILLIS
                    distance at SHAKE_STEP
                    -distance at SHAKE_STEP * 2
                    distance / 2 at SHAKE_STEP * 2 + SHAKE_STEP
                },
            )
        }
    }
    return shake
}
