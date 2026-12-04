package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.security.AdvancedProtectionStatus
import kotlinx.coroutines.flow.MutableStateFlow

class FakeAdvancedProtection(
    enabled: Boolean,
) : AdvancedProtectionStatus {
    override val isEnabled = MutableStateFlow(enabled)
}
