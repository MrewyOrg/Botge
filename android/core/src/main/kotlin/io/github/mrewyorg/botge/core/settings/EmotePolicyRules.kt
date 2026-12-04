package io.github.mrewyorg.botge.core.settings

import io.github.mrewyorg.botge.core.api.EmotePolicy
import io.github.mrewyorg.botge.core.emotes.SevenTvId

/** Most roles a policy may allow; the server enforces the same limit. */
public const val MAX_ROLES: Int = 25

/** The policy with the set ID trimmed and a blank one removed. */
public val EmotePolicy.normalized: EmotePolicy
    get() = copy(sevenTvSet = sevenTvSet?.trim()?.ifEmpty { null })

/** Whether the 7TV set is empty or a valid 7TV ID. */
public val EmotePolicy.isSevenTvSetValid: Boolean
    get() = normalized.sevenTvSet?.let(SevenTvId::isValid) ?: true

/** Whether the server accepts the whole policy. */
public val EmotePolicy.isValid: Boolean
    get() = isSevenTvSetValid && allowedRoleIds.size <= MAX_ROLES

/**
 * The policy with [roleId] turned on or off, up to [MAX_ROLES] roles.
 *
 * @param roleId The role to toggle.
 * @return The new policy, or `null` when the role cannot be added because the list is full.
 */
public fun EmotePolicy.toggling(roleId: String): EmotePolicy? =
    when {
        roleId in allowedRoleIds -> copy(allowedRoleIds = allowedRoleIds - roleId)
        allowedRoleIds.size < MAX_ROLES -> copy(allowedRoleIds = allowedRoleIds + roleId)
        else -> null
    }
