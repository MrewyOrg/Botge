package io.github.mrewyorg.botge.ui

import androidx.compose.ui.unit.dp

/** Shared spacing and sizes, so screens line up on phones and tablets. */
object Metrics {
    /** Space between related elements. */
    val spacing = 16.dp

    /** Space inside compact elements. */
    val tightSpacing = 8.dp

    /** Widest a column of text or a list grows on tablets and foldables. */
    val readableWidth = 640.dp

    /** Widest the login column grows. */
    val loginWidth = 480.dp

    /** The app logo on the login screen. */
    val logoSize = 96.dp

    /** The logo's corner radius, matching the launcher icon's shape. */
    val logoCornerRadius = 22.dp

    /** A server icon in the list. */
    val serverIconSize = 40.dp

    /** An emote image in the grid. */
    val emoteTileSize = 56.dp

    /** The narrowest grid column; wider screens fit more columns. */
    val emoteColumnWidth = 88.dp

    /** An emote image in the preview sheet. */
    val emotePreviewSize = 128.dp

    /** Horizontal space inside small badges. */
    val badgePadding = 4.dp
}
