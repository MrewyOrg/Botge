package io.github.mrewyorg.botge.testing

/** A 7TV set ID the policy accepts. */
const val SET_ID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"

/** Saved voice settings with two joinable channels. */
const val VOICE_JSON =
    """{"voice":{"channelId":"c1","statusEnabled":true,"statusEmoji":"🎮 Gaming"},""" +
        """"channels":[{"id":"c1","name":"Lounge"},{"id":"c2","name":"Stage"}]}"""

/** A saved policy with one allowed role, and three roles. */
const val POLICY_JSON =
    """{"sevenTvSet":"$SET_ID","allowEveryone":false,"allowedRoles":["r1"],""" +
        """"roles":[{"id":"r1","name":"Mods"},{"id":"r2","name":"VIP"},{"id":"r3","name":"Artists"}]}"""

/**
 * Answers every settings read with the saved values above and a red border.
 *
 * @param border The saved border, or empty for none.
 */
fun FakeTransport.routeSettings(border: String = "FF0000") {
    route("/settings", 200, VOICE_JSON)
    route("/settings/emotes/read", 200, POLICY_JSON)
    route("/settings/border/read", 200, """{"color":"$border"}""")
}

/**
 * A room state message.
 *
 * @param phase The phase.
 * @param fields More state fields, as JSON members.
 * @return The message text.
 */
fun stateMessage(
    phase: String,
    fields: String = "",
): String {
    val extra = if (fields.isEmpty()) "" else ",$fields"
    return """{"type":"state","state":{"phase":"$phase","round":0,"rounds":5,"roundMs":20000,""" +
        """"players":[{"id":"42","score":3},{"id":"9001","score":1}]$extra}}"""
}

/** A ticket answer for the local player `42`. */
const val TICKET_JSON = """{"ticket":"t1","userId":"42"}"""
