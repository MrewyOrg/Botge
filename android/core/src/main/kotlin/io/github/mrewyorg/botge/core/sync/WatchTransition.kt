package io.github.mrewyorg.botge.core.sync

/**
 * Output of a watch reducer transition.
 *
 * @property status Updated watch status after applying the input.
 * @property effects Ordered side effects to perform.
 */
public data class WatchTransition(
    val status: WatchStatus,
    val effects: List<WatchEffect>,
)
