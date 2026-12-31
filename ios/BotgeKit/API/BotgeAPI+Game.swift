internal import BotgeClientFFI

extension BotgeAPI {
  /// Issues a one-use ticket for a Guess room after Botge checks server membership.
  ///
  /// - Parameters:
  ///   - room: The room to join.
  ///   - guild: The Discord server ID.
  /// - Returns: The ticket and the user's Discord account ID.
  /// - Throws: ``APIError/rejected(_:)`` while too many tickets are waiting, and other
  ///   ``APIError`` cases for rejected or failed requests.
  func gameTicket(room: GameRoomCode, guild: String)
    async throws(APIError) -> BotgeClientFFI.GameTicket
  {
    // swiftformat:disable acronyms
    let requestJSON = try CoreBridge.encode {
      try encodeJoinGameRequest(
        req: JoinGameRequest(guildId: guild, instanceId: room.instanceID)
      )
    }
    // swiftformat:enable acronyms
    let raw = try await postRaw("game/join", jsonBody: requestJSON)
    return try CoreBridge.decode(raw, using: parseGameTicket)
  }
}
