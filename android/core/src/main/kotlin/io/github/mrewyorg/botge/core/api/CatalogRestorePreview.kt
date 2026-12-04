package io.github.mrewyorg.botge.core.api

import kotlinx.serialization.Serializable

/**
 * What restoring a revision would change, from `POST /catalog/history/preview`.
 *
 * @property currentRevision The revision that must still be current when the restore is confirmed.
 * @property targetRevision The revision selected for restoration.
 * @property added Names of emotes to add.
 * @property removed Names of emotes to remove.
 * @property updated Names of emotes with changed details.
 * @property orderChanged Whether the precedence of retained emotes changes.
 * @property currentSettings The current saved policy.
 * @property restoredSettings The policy selected for restoration.
 */
@Serializable
public data class CatalogRestorePreview(
    val currentRevision: Long,
    val targetRevision: Long,
    val added: List<String> = emptyList(),
    val removed: List<String> = emptyList(),
    val updated: List<String> = emptyList(),
    val orderChanged: Boolean = false,
    val currentSettings: EmotePolicy,
    val restoredSettings: EmotePolicy,
) {
    /** Whether confirming this preview would change the catalog. */
    val hasChanges: Boolean
        get() =
            added.isNotEmpty() ||
                removed.isNotEmpty() ||
                updated.isNotEmpty() ||
                orderChanged ||
                currentSettings != restoredSettings
}
