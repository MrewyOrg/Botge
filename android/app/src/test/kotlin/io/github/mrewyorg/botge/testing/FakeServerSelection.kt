package io.github.mrewyorg.botge.testing

import io.github.mrewyorg.botge.servers.ServerSelection
import kotlinx.coroutines.flow.MutableStateFlow

class FakeServerSelection : ServerSelection {
    override val selectedId = MutableStateFlow<String?>(null)

    override fun select(id: String) {
        selectedId.value = id
    }

    override fun clear() {
        selectedId.value = null
    }
}
