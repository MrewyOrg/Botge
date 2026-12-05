package io.github.mrewyorg.botge.guess

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.LazyListScope
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.material3.Button
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextAlign
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.game.GamePhase
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.core.game.GameState
import io.github.mrewyorg.botge.core.game.rank
import io.github.mrewyorg.botge.ui.Metrics

/**
 * A connected room: the round, recent guesses and the scoreboard.
 *
 * @param room The open room.
 * @param game The room state.
 * @param state What the Guess tab shows.
 * @param onStart Starts a match.
 * @param modifier Modifier for the list.
 */
@Composable
fun GuessPlay(
    room: GameRoomCode,
    game: GameState,
    state: GuessUiState,
    onStart: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val blank = stringResource(R.string.guess_blank)
    LazyColumn(
        horizontalAlignment = Alignment.CenterHorizontally,
        modifier = modifier.testTag("guess.play"),
    ) {
        item(key = "stage") { GuessStage(game, state.imageUrl, state.receivedAt) }
        item(key = "status") { RoundStatus(room, game, state, blank, onStart) }
        if ((game.phase == GamePhase.Round || game.phase == GamePhase.Reveal) &&
            game.guesses.isNotEmpty()
        ) {
            guesses(game, state.player)
        }
        scores(game, state.player)
    }
}

/** Keeps the status a readable width on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

@Composable
private fun RoundStatus(
    room: GameRoomCode,
    game: GameState,
    state: GuessUiState,
    blank: String,
    onStart: () -> Unit,
) {
    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
        modifier = readable.fillMaxWidth().padding(horizontal = Metrics.spacing),
    ) {
        if (game.round > 0 && game.phase != GamePhase.Lobby) {
            Text(
                text = stringResource(R.string.guess_round, game.round, game.rounds),
                style = MaterialTheme.typography.labelLarge,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )
        }
        Text(
            text = gameStatus(game, state.player, state.isLastGuessWrong),
            style = MaterialTheme.typography.titleMedium,
            textAlign = TextAlign.Center,
            // TalkBack reads each change: a wrong guess, who named the emote, the winner.
            modifier =
                Modifier
                    .semantics { liveRegion = LiveRegionMode.Polite }
                    .testTag("guess.status"),
        )
        Hint(game, blank)
        if (state.connection == GuessConnection.Reconnecting) {
            Text(
                text = stringResource(R.string.guess_reconnecting),
                style = MaterialTheme.typography.bodySmall,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )
        }
        RoomControls(room, game, onStart)
    }
}

/**
 * The masked name while the round is open, with spaced letters.
 *
 * @param game The room state.
 * @param blank The spoken word for a hidden letter.
 */
@Composable
private fun Hint(
    game: GameState,
    blank: String,
) {
    val hint = game.hint
    if (game.phase == GamePhase.Round && hint != null) {
        val spoken = stringResource(R.string.guess_hint, hint.replace("_", " $blank "))
        Text(
            text = hint.toList().joinToString(" "),
            style = MaterialTheme.typography.headlineSmall,
            fontFamily = FontFamily.Monospace,
            fontWeight = FontWeight.SemiBold,
            modifier = Modifier.semantics { contentDescription = spoken }.testTag("guess.hint"),
        )
    }
}

/**
 * The room code to share in the lobby, and the start button between matches.
 *
 * @param room The open room.
 * @param game The room state.
 * @param onStart Starts a match.
 */
@Composable
private fun RoomControls(
    room: GameRoomCode,
    game: GameState,
    onStart: () -> Unit,
) {
    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.spacedBy(Metrics.tightSpacing),
    ) {
        if (game.phase == GamePhase.Lobby) {
            Text(
                text = "${stringResource(R.string.guess_code)}: ${room.code}",
                fontFamily = FontFamily.Monospace,
                modifier = Modifier.testTag("guess.codeLabel"),
            )
        }
        if (!game.phase.isPlaying) {
            val isFinal = game.phase == GamePhase.Final
            val label = if (isFinal) R.string.guess_play_again else R.string.guess_start
            Button(onClick = onStart, modifier = Modifier.fillMaxWidth().testTag("guess.start")) {
                Text(stringResource(label))
            }
        }
    }
}

private fun LazyListScope.guesses(
    game: GameState,
    player: String?,
) {
    item(key = "guessesTitle") { SectionTitle(stringResource(R.string.guess_guesses)) }
    itemsIndexed(game.guesses, key = { index, _ -> "guess$index" }) { _, guess ->
        ListItem(
            supportingContent = { Text(playerName(guess.id, player)) },
            modifier = readable,
        ) {
            Text(guess.text)
        }
    }
}

private fun LazyListScope.scores(
    game: GameState,
    player: String?,
) {
    item(key = "scoresTitle") { SectionTitle(stringResource(R.string.guess_scores)) }
    itemsIndexed(game.players, key = { _, score -> "score${score.id}" }) { _, score ->
        val isPlayer = score.id == player
        val weight = if (isPlayer) FontWeight.SemiBold else FontWeight.Normal
        ListItem(
            leadingContent = {
                Text(
                    (game.rank(score.id) ?: 0).toString(),
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
            },
            trailingContent = {
                Text(
                    score.score.toString(),
                    style = MaterialTheme.typography.titleMedium,
                    fontWeight = FontWeight.SemiBold,
                )
            },
            modifier = readable.testTag("guess.score.${score.id}"),
        ) {
            Text(playerName(score.id, player), fontWeight = weight)
        }
    }
}

@Composable
private fun SectionTitle(
    text: String,
    modifier: Modifier = Modifier,
) {
    Text(
        text = text,
        style = MaterialTheme.typography.titleSmall,
        color = MaterialTheme.colorScheme.primary,
        modifier =
            modifier
                .widthIn(max = Metrics.readableWidth)
                .fillMaxWidth()
                .padding(horizontal = Metrics.spacing, vertical = Metrics.tightSpacing),
    )
}
