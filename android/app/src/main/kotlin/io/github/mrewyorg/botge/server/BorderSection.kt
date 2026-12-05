package io.github.mrewyorg.botge.server

import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.selection.selectable
import androidx.compose.foundation.selection.selectableGroup
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Text
import androidx.compose.material3.ripple
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.luminance
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.input.KeyboardCapitalization
import androidx.compose.ui.unit.dp
import io.github.mrewyorg.botge.R
import io.github.mrewyorg.botge.core.settings.BorderColor
import io.github.mrewyorg.botge.ui.Metrics

/** Colors offered with one tap, with the names screen readers speak; any other can be typed. */
private val swatches =
    listOf(
        0xFFFFFF to R.string.server_border_white,
        0xF44336 to R.string.server_border_red,
        0xFF9800 to R.string.server_border_orange,
        0xFFEB3B to R.string.server_border_yellow,
        0x4CAF50 to R.string.server_border_green,
        0x009688 to R.string.server_border_teal,
        0x2196F3 to R.string.server_border_blue,
        0x9C27B0 to R.string.server_border_purple,
        0xE91E63 to R.string.server_border_pink,
        0x000000 to R.string.server_border_black,
    ).map { (rgb, name) -> BorderColor(rgb) to name }

/** A color swatch's diameter. */
private val swatchSize = 40.dp

/** A swatch's touch target, the minimum for accessible touch targets. */
private val swatchTouchSize = 48.dp

/** How far a swatch's touch target reaches past its circle on each side. */
private val swatchInset = (swatchTouchSize - swatchSize) / 2

/** How much a disabled control fades. */
private const val DISABLED_ALPHA = 0.38f

/** Luminance above which a check mark on a swatch is drawn dark. */
private const val LIGHT_LUMINANCE = 0.5f

/**
 * The member's own emote border, which applies in every server.
 *
 * @param drafts The values being edited.
 * @param onEnabledChange Turns the border on or off.
 * @param onPick Picks the color.
 * @param modifier Modifier for the section.
 */
@Composable
fun BorderSection(
    drafts: ServerDrafts,
    onEnabledChange: (Boolean) -> Unit,
    onPick: (BorderColor) -> Unit,
    modifier: Modifier = Modifier,
) {
    SettingsSection(
        title = stringResource(R.string.server_border),
        footer = stringResource(R.string.server_border_detail),
        modifier = modifier,
    ) {
        SwitchRow(
            title = stringResource(R.string.server_border_enabled),
            isChecked = drafts.isBorderEnabled,
            onCheckedChange = onEnabledChange,
            modifier = Modifier.testTag("server.border.enabled"),
        )
        // Each 48dp touch target already leaves a gap between the 40dp circles.
        FlowRow(
            modifier =
                Modifier
                    .padding(horizontal = Metrics.spacing - swatchInset)
                    .alpha(if (drafts.isBorderEnabled) 1f else DISABLED_ALPHA)
                    .selectableGroup(),
        ) {
            swatches.forEach { (color, name) ->
                Swatch(
                    color = color,
                    name = stringResource(name),
                    isSelected = drafts.borderPick == color,
                    isEnabled = drafts.isBorderEnabled,
                    onPick = onPick,
                )
            }
        }
        HexField(drafts, onPick)
    }
}

/**
 * Types any color as six hexadecimal digits.
 *
 * @param drafts The values being edited.
 * @param onPick Picks the color once the text is valid.
 * @param modifier Modifier for the field.
 */
@Composable
private fun HexField(
    drafts: ServerDrafts,
    onPick: (BorderColor) -> Unit,
    modifier: Modifier = Modifier,
) {
    var text by rememberSaveable(drafts.borderPick) { mutableStateOf(drafts.borderPick.hex) }
    val isValid = BorderColor.parse(text) != null
    val invalidText: @Composable () -> Unit = {
        FieldError(stringResource(R.string.server_border_invalid))
    }
    OutlinedTextField(
        value = text,
        onValueChange = { typed ->
            text = typed.take(HEX_FIELD_LENGTH).uppercase()
            BorderColor.parse(text)?.let(onPick)
        },
        label = { Text(stringResource(R.string.server_border_color)) },
        prefix = { Text("#") },
        leadingIcon = { ColorDot(drafts.borderPick) },
        isError = !isValid,
        supportingText = invalidText.takeUnless { isValid },
        enabled = drafts.isBorderEnabled,
        singleLine = true,
        keyboardOptions =
            KeyboardOptions(
                capitalization = KeyboardCapitalization.Characters,
                autoCorrectEnabled = false,
            ),
        modifier =
            modifier
                .fillMaxWidth()
                .padding(horizontal = Metrics.spacing)
                .testTag("server.border.hex"),
    )
}

/** Characters the hex field keeps; a `#` is typed by the prefix. */
private const val HEX_FIELD_LENGTH = 6

/**
 * One preset color.
 *
 * @param color The color.
 * @param name The color's name, for screen readers.
 * @param isSelected Whether it is the picked color.
 * @param isEnabled Whether the border is on.
 * @param onPick Picks the color.
 * @param modifier Modifier for the swatch.
 */
@Composable
private fun Swatch(
    color: BorderColor,
    name: String,
    isSelected: Boolean,
    isEnabled: Boolean,
    onPick: (BorderColor) -> Unit,
    modifier: Modifier = Modifier,
) {
    Box(
        contentAlignment = Alignment.Center,
        modifier =
            modifier
                .size(swatchTouchSize)
                .semantics { contentDescription = name }
                .testTag("server.border.swatch.${color.hex}")
                .selectable(
                    selected = isSelected,
                    enabled = isEnabled,
                    role = Role.RadioButton,
                    interactionSource = null,
                    indication = ripple(bounded = false, radius = swatchSize / 2),
                    onClick = { onPick(color) },
                ),
    ) {
        SwatchCircle(color, isSelected)
    }
}

/**
 * The swatch's visible circle, with a check mark when picked.
 *
 * @param color The color.
 * @param isSelected Whether it is the picked color.
 */
@Composable
private fun SwatchCircle(
    color: BorderColor,
    isSelected: Boolean,
) {
    Box(
        contentAlignment = Alignment.Center,
        modifier =
            Modifier
                .size(swatchSize)
                .clip(CircleShape)
                .background(color.composeColor)
                .border(1.dp, MaterialTheme.colorScheme.outline, CircleShape),
    ) {
        if (isSelected) {
            Icon(
                painter = painterResource(R.drawable.ic_check),
                contentDescription = null,
                tint =
                    if (color.composeColor.luminance() >
                        LIGHT_LUMINANCE
                    ) {
                        Color.Black
                    } else {
                        Color.White
                    },
            )
        }
    }
}

/**
 * The picked color beside the hex field.
 *
 * @param color The color.
 * @param modifier Modifier for the dot.
 */
@Composable
private fun ColorDot(
    color: BorderColor,
    modifier: Modifier = Modifier,
) {
    Box(
        modifier =
            modifier
                .size(Metrics.spacing + Metrics.tightSpacing)
                .clip(CircleShape)
                .background(color.composeColor)
                .border(1.dp, MaterialTheme.colorScheme.outline, CircleShape),
    )
}

/** The color as a Compose color. */
private val BorderColor.composeColor: Color
    get() = Color(red, green, blue)
