package io.github.mrewyorg.botge.servers

import io.github.mrewyorg.botge.core.api.SharedGuild
import java.net.URI
import java.net.URISyntaxException

/** The host of Discord's CDN. */
private const val DISCORD_CDN = "cdn.discordapp.com"

/** An icon file name: the icon hash, optionally `a_` for an animated icon, and an image type. */
private val ICON_FILE = Regex("(a_)?[0-9a-f]{32}\\.(png|webp|jpg|jpeg|gif)")

/** The only query Discord's CDN takes for an icon: the image size. */
private val SIZE_QUERY = Regex("size=[0-9]{1,4}")

/**
 * The server's icon URL, when it is this server's icon on Discord's CDN.
 *
 * The URL comes from the Botge server and the image loader would otherwise open any URL or
 * scheme it names, so anything else shows the server's initials instead, as emote images accept
 * only the 7TV CDN.
 *
 * @receiver The server.
 * @return The icon URL, or `null`.
 */
internal val SharedGuild.iconUrl: String?
    get() {
        val text = icon ?: return null
        val uri =
            try {
                URI(text)
            } catch (_: URISyntaxException) {
                return null
            }
        val parts = uri.rawPath?.split('/').orEmpty()
        val isDiscordIcon =
            uri.scheme == "https" &&
                uri.rawAuthority == DISCORD_CDN &&
                uri.rawFragment == null &&
                (uri.rawQuery == null || SIZE_QUERY.matches(uri.rawQuery)) &&
                parts.size == ICON_PATH_PARTS &&
                parts[1] == "icons" &&
                parts[2] == id &&
                ICON_FILE.matches(parts[3])
        return text.takeIf { isDiscordIcon }
    }

/** Parts of `/icons/<server ID>/<file>` split at slashes, with the empty one before the first. */
private const val ICON_PATH_PARTS = 4
