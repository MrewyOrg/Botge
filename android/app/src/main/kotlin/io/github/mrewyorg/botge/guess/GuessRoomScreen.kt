package io.github.mrewyorg.botge.guess

import android.content.Intent
import androidx.activity.compose.BackHandler
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilledTonalButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.servers.userMessage
import io.github.mrewyorg.botge.ui.Placeholder

/**
 * A Guess room: the round, the scoreboard, the guess field and the room's controls.
 *
 * @param guild The server whose emotes the game shows.
 * @param room The open room.
 * @param state What the Guess tab shows.
 * @param actions What the Guess tab can ask for.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun GuessRoomScreen(
    guild: SharedGuild,
    room: GameRoomCode,
    state: GuessUiState,
    actions: GuessActions,
    modifier: Modifier = Modifier,
) {
    var isConfirmingLeave by rememberSaveable { mutableStateOf(false) }
    val leave = {
        if (state.game?.phase?.isPlaying == true) isConfirmingLeave = true else actions.onLeave()
    }
    BackHandler(onBack = leave)
    Scaffold(
        modifier = modifier,
        topBar = {
            TopAppBar(
                title = {
                    Text(
                        stringResource(R.string.guess_room, room.code),
                        modifier = Modifier.testTag("guess.room"),
                    )
                },
                navigationIcon = {
                    IconButton(onClick = leave, modifier = Modifier.testTag("guess.leave")) {
                        Icon(
                            painterResource(R.drawable.ic_close),
                            contentDescription = stringResource(R.string.guess_leave),
                        )
                    }
                },
                actions = { InviteButton(guild, room) },
            )
        },
        bottomBar = {
            if (state.connection !is GuessConnection.Failed &&
                state.game?.phase?.isPlaying == true
            ) {
                GuessInputBar(
                    state = state,
                    onGuessChange = actions.onGuessChange,
                    onSubmit = actions.onSubmit,
                    onShake = actions.onWrongGuessShown,
                )
            }
        },
    ) { padding ->
        RoomContent(room, state, actions, Modifier.padding(padding).fillMaxSize())
    }
    if (isConfirmingLeave) {
        LeaveConfirmation(
            onLeave = {
                isConfirmingLeave = false
                actions.onLeave()
            },
            onDismiss = { isConfirmingLeave = false },
        )
    }
}

@Composable
private fun RoomContent(
    room: GameRoomCode,
    state: GuessUiState,
    actions: GuessActions,
    modifier: Modifier = Modifier,
) {
    val connection = state.connection
    val game = state.game
    when {
        connection is GuessConnection.Failed -> {
            Placeholder(
                title = stringResource(R.string.guess_unreachable),
                detail = connection.roomMessage ?: connection.error?.userMessage,
                modifier = modifier,
            ) {
                FilledTonalButton(
                    onClick = actions.onRetry,
                    modifier = Modifier.testTag("guess.retry"),
                ) {
                    Text(stringResource(R.string.try_again))
                }
            }
        }

        game == null -> {
            Placeholder(
                title = stringResource(R.string.guess_joining, room.code),
                modifier = modifier,
            ) {
                CircularProgressIndicator()
            }
        }

        else -> {
            GuessPlay(room, game, state, actions.onStart, modifier)
        }
    }
}

@Composable
private fun InviteButton(
    guild: SharedGuild,
    room: GameRoomCode,
    modifier: Modifier = Modifier,
) {
    val context = LocalContext.current
    val text = stringResource(R.string.guess_invite_text, guild.name, room.code)
    val title = stringResource(R.string.guess_invite)
    IconButton(
        onClick = {
            val send =
                Intent(
                    Intent.ACTION_SEND,
                ).setType("text/plain").putExtra(Intent.EXTRA_TEXT, text)
            context.startActivity(Intent.createChooser(send, title))
        },
        modifier = modifier.testTag("guess.invite"),
    ) {
        Icon(painterResource(R.drawable.ic_share), contentDescription = title)
    }
}

@Composable
private fun LeaveConfirmation(
    onLeave: () -> Unit,
    onDismiss: () -> Unit,
) {
    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(stringResource(R.string.guess_leave_title)) },
        text = { Text(stringResource(R.string.guess_leave_detail)) },
        confirmButton = {
            TextButton(onClick = onLeave, modifier = Modifier.testTag("guess.confirmLeave")) {
                Text(stringResource(R.string.guess_leave_confirm))
            }
        },
        dismissButton = {
            TextButton(onClick = onDismiss) { Text(stringResource(R.string.cancel)) }
        },
    )
}
