package io.github.mrewyorg.botge.about

import androidx.activity.compose.BackHandler
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.produceState
import androidx.compose.runtime.remember
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import io.github.mrewyorg.botge.BuildConfig

/**
 * About & legal and the documents it opens; system back steps out one level at a time.
 *
 * @param onClose Returns to the server list.
 * @param modifier Modifier for the screen.
 */
@Composable
fun AboutRoute(
    onClose: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val context = LocalContext.current
    val documents = remember(context) { LegalDocuments(context.assets) }
    var open by rememberSaveable { mutableStateOf<LegalDocument?>(null) }
    val shown = open
    if (shown == null) {
        BackHandler(onBack = onClose)
        AboutScreen(
            version = "${BuildConfig.VERSION_NAME} (${BuildConfig.VERSION_CODE})",
            onOpen = { open = it },
            onBack = onClose,
            modifier = modifier,
        )
    } else {
        BackHandler { open = null }
        val text by produceState<LegalText?>(null, shown) { value = documents.read(shown) }
        LegalDocumentScreen(shown, text, onBack = { open = null }, modifier = modifier)
    }
}
