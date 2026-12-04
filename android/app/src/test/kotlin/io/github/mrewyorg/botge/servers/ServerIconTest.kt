package io.github.mrewyorg.botge.servers

import io.github.mrewyorg.botge.core.api.SharedGuild
import org.junit.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ServerIconTest {
    private val hash = "0123456789abcdef0123456789abcdef"

    private fun guild(icon: String?) = SharedGuild(ID, "Alpha", icon)

    @Test
    fun acceptsThisServersIconOnDiscordsCdn() {
        listOf(
            "https://cdn.discordapp.com/icons/$ID/$hash.webp",
            "https://cdn.discordapp.com/icons/$ID/a_$hash.gif",
            "https://cdn.discordapp.com/icons/$ID/$hash.png?size=128",
        ).forEach { url -> assertEquals(url, guild(url).iconUrl) }
    }

    @Test
    fun refusesAnythingElse() {
        listOf(
            null,
            "",
            "not a url",
            "http://cdn.discordapp.com/icons/$ID/$hash.png",
            "https://evil.example/icons/$ID/$hash.png",
            "https://cdn.discordapp.com.evil.example/icons/$ID/$hash.png",
            "https://user@cdn.discordapp.com/icons/$ID/$hash.png",
            "https://cdn.discordapp.com:8443/icons/$ID/$hash.png",
            "https://cdn.discordapp.com/icons/999/$hash.png",
            "https://cdn.discordapp.com/avatars/$ID/$hash.png",
            "https://cdn.discordapp.com/icons/$ID/$hash.svg",
            "https://cdn.discordapp.com/icons/$ID/../$hash.png",
            "https://cdn.discordapp.com/icons/$ID/x/$hash.png",
            "https://cdn.discordapp.com/icons/$ID/$hash.png?size=1&x=2",
            "https://cdn.discordapp.com/icons/$ID/$hash.png#f",
            "file:///data/data/io.github.mrewyorg.botge/no_backup/discord.tokens.secret",
            "content://media/external/images/1",
        ).forEach { url -> assertNull(guild(url).iconUrl, url) }
    }

    private companion object {
        const val ID = "123456789012345678"
    }
}
