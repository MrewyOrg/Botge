package io.github.mrewyorg.botge.guess

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.text.KeyboardActions
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.Button
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.input.ImeAction
import androidx.compose.ui.text.input.KeyboardCapitalization
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.api.SharedGuild
import io.github.mrewyorg.botge.core.game.GameRoomCode
import io.github.mrewyorg.botge.ui.Metrics

/**
 * Creates a new Guess room or joins one by its code.
 *
 * @param guild The server whose emotes the game shows.
 * @param onOpen Opens a room.
 * @param modifier Modifier for the screen.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun GuessStartScreen(
    guild: SharedGuild,
    onOpen: (GameRoomCode) -> Unit,
    modifier: Modifier = Modifier,
) {
    Scaffold(
        modifier = modifier,
        topBar = { TopAppBar(title = { Text(stringResource(R.string.nav_guess)) }) },
    ) { padding ->
        val scrolling = Modifier.padding(padding).fillMaxSize()
        Box(
            contentAlignment = Alignment.TopCenter,
            modifier = scrolling.verticalScroll(rememberScrollState()),
        ) {
            RoomChoices(guild, onOpen)
        }
    }
}

/**
 * Creating a room, and joining one by code.
 *
 * @param guild The server whose emotes the game shows.
 * @param onOpen Opens a room.
 */
@Composable
private fun RoomChoices(
    guild: SharedGuild,
    onOpen: (GameRoomCode) -> Unit,
) {
    Column(
        verticalArrangement = Arrangement.spacedBy(Metrics.spacing),
        modifier = readable.fillMaxWidth().padding(Metrics.spacing),
    ) {
        Button(
            onClick = { onOpen(GameRoomCode.random()) },
            modifier = Modifier.fillMaxWidth().testTag("guess.create"),
        ) {
            Icon(painterResource(R.drawable.ic_add), contentDescription = null)
            Text(
                stringResource(R.string.guess_create),
                modifier = Modifier.padding(start = Metrics.tightSpacing),
            )
        }
        Explanation(stringResource(R.string.guess_create_detail, guild.name))
        Text(
            text = stringResource(R.string.guess_join_title),
            style = MaterialTheme.typography.titleMedium,
            modifier = Modifier.padding(top = Metrics.spacing),
        )
        JoinForm(onOpen)
        Explanation(stringResource(R.string.guess_join_detail))
    }
}

/**
 * The room code field and its Join button.
 *
 * @param onOpen Opens the typed room.
 */
@Composable
private fun JoinForm(onOpen: (GameRoomCode) -> Unit) {
    var code by rememberSaveable { mutableStateOf("") }
    val typed = GameRoomCode.parse(code)
    Column(verticalArrangement = Arrangement.spacedBy(Metrics.spacing)) {
        OutlinedTextField(
            value = code,
            onValueChange = { code = it },
            label = { Text(stringResource(R.string.guess_code)) },
            singleLine = true,
            keyboardOptions =
                KeyboardOptions(
                    capitalization = KeyboardCapitalization.Characters,
                    autoCorrectEnabled = false,
                    imeAction = ImeAction.Go,
                ),
            keyboardActions = KeyboardActions(onGo = { typed?.let(onOpen) }),
            modifier = Modifier.fillMaxWidth().testTag("guess.code"),
        )
        OutlinedButton(
            onClick = { typed?.let(onOpen) },
            enabled = typed != null,
            modifier = Modifier.fillMaxWidth().testTag("guess.join"),
        ) {
            Text(stringResource(R.string.guess_join))
        }
    }
}

/** Keeps the choices a readable width on tablets. */
private val readable = Modifier.widthIn(max = Metrics.readableWidth)

@Composable
private fun Explanation(
    text: String,
    modifier: Modifier = Modifier,
) {
    Text(
        text = text,
        style = MaterialTheme.typography.bodyMedium,
        color = MaterialTheme.colorScheme.onSurfaceVariant,
        modifier = modifier,
    )
}
