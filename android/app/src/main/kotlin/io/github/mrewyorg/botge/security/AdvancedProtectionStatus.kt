package io.github.mrewyorg.botge.security

import kotlinx.coroutines.flow.StateFlow

/**
 * Reports Android Advanced Protection, the counterpart of the iPhone's Lockdown Mode.
 *
 * Advanced Protection blocks sideloading, restricts USB data and hardens the browser that shows
 * Discord's login page. The app keeps working with it on and says when a step may be slower.
 */
interface AdvancedProtectionStatus {
    /** Whether Advanced Protection is on; updates while the app runs. */
    val isEnabled: StateFlow<Boolean>
}
