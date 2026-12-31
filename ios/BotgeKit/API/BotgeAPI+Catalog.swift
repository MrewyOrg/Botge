internal import BotgeClientFFI
import Foundation

// swiftformat:disable acronyms

extension BotgeAPI {
  /// Most emotes one batch request may change; the server enforces the same limit.
  public static let maxBatch = 12

  /// Loads a server's catalog and the member's emote permissions.
  ///
  /// - Parameter guild: The Discord server ID.
  /// - Returns: The emotes and the member's permissions.
  /// - Throws: ``APIError`` for rejected, failed, or malformed requests.
  public func catalog(guild: String) async throws(APIError) -> Catalog {
    let requestJSON = try CoreBridge.encode {
      try encodeGuildRequest(req: GuildRequest(guildId: guild))
    }
    let raw = try await postRaw("catalog", jsonBody: requestJSON)
    let page = try CoreBridge.decode(raw, using: parseCatalogPage)
    return CoreBridge.catalog(from: page)
  }

  /// Adds a 7TV emote to the server and returns the server's confirmation.
  ///
  /// - Parameters:
  ///   - guild: The Discord server ID.
  ///   - sevenTVID: The 7TV emote ID.
  /// - Returns: The server's confirmation message.
  /// - Throws: ``APIError/rejected(_:)`` for a name or ID conflict or a full list, and other
  ///   ``APIError`` cases for failed requests.
  public func addEmote(guild: String, sevenTVID: String) async throws(APIError) -> String {
    let requestJSON = try CoreBridge.encode {
      try encodeChangeEmoteRequest(req: ChangeEmoteRequest(guildId: guild, emoteId: sevenTVID))
    }
    let raw = try await postRaw("emotes", jsonBody: requestJSON)
    return try CoreBridge.decode(raw, using: parseAddEmoteResponse).message
  }

  /// Removes an individually added 7TV emote from the server.
  ///
  /// - Parameters:
  ///   - guild: The Discord server ID.
  ///   - sevenTVID: The 7TV emote ID.
  /// - Returns: The server's confirmation message.
  /// - Throws: ``APIError/notFound(_:)`` when the server never added it, and other
  ///   ``APIError`` cases for failed requests.
  public func removeEmote(guild: String, sevenTVID: String) async throws(APIError) -> String {
    let requestJSON = try CoreBridge.encode {
      try encodeChangeEmoteRequest(req: ChangeEmoteRequest(guildId: guild, emoteId: sevenTVID))
    }
    let raw = try await postRaw("emotes/remove", jsonBody: requestJSON)
    return try CoreBridge.decode(raw, using: parseRemoveEmoteResponse).message
  }

  /// Applies `action` to up to ``maxBatch`` distinct 7TV emotes, one result per ID in order.
  ///
  /// Each item is saved independently, so failed items can be retried alone.
  ///
  /// - Parameters:
  ///   - guild: The Discord server ID.
  ///   - action: The change to apply.
  ///   - sevenTVIDs: Distinct 7TV emote IDs, at most `maxBatch`.
  /// - Returns: One result per ID, in request order.
  /// - Throws: ``APIError/rejected(_:)`` for an empty, oversized or duplicated list, and other
  ///   ``APIError`` cases when the whole request fails.
  public func changeEmotes(guild: String, action: EmoteAction, sevenTVIDs: [String])
    async throws(APIError) -> [EmoteChange]
  {
    guard (1 ... Self.maxBatch).contains(sevenTVIDs.count),
          Set(sevenTVIDs).count == sevenTVIDs.count
    else {
      throw .rejected("Choose between 1 and \(Self.maxBatch) different emotes.")
    }

    let requestJSON = try CoreBridge.encode {
      try encodeChangeEmotesRequest(
        req: ChangeEmotesRequest(
          guildId: guild,
          action: CoreBridge.ffiEmoteAction(from: action),
          emoteIds: sevenTVIDs
        )
      )
    }
    let raw = try await postRaw("emotes/batch", jsonBody: requestJSON)
    let changes = try CoreBridge.decode(raw, using: parseEmoteChangesStrict)
    return changes.map(CoreBridge.emoteChange(from:))
  }

  /// Issues a one-use ticket for a catalog watch connection.
  ///
  /// - Parameter guild: The Discord server ID.
  /// - Returns: The ticket to present in the connection's first message.
  /// - Throws: ``APIError`` for rejected or failed requests.
  func watchTicket(guild: String) async throws(APIError) -> String {
    let requestJSON = try CoreBridge.encode {
      try encodeGuildRequest(req: GuildRequest(guildId: guild))
    }
    let raw = try await postRaw("catalog/watch", jsonBody: requestJSON)
    return try CoreBridge.decode(raw, using: parseWatchTicket).ticket
  }

  /// The WebSocket URL for `path`, using `wss` for HTTPS deployments.
  ///
  /// - Parameter path: The route below the API base URL.
  /// - Returns: The `ws` or `wss` URL, or `nil` if the base URL cannot be converted.
  func socketURL(_ path: String) -> URL? {
    guard let raw = try? socketWsUrl(apiBaseUrl: baseURL.absoluteString, suffix: path) else {
      return nil
    }

    return URL(string: raw)
  }
}

// swiftformat:enable acronyms
