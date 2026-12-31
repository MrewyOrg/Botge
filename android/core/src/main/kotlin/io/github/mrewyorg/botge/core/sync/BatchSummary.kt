package io.github.mrewyorg.botge.core.sync

/**
 * Summary of applying a `/app/v1/emotes/batch` response to the selection set.
 *
 * @property succeeded Number of items reported `ok: true`.
 * @property failed Number of items reported `ok: false`.
 * @property remainingSelected Remaining selected 7TV IDs (retaining only failed items).
 */
public data class BatchSummary(
    val succeeded: Int,
    val failed: Int,
    val remainingSelected: List<String>,
)
