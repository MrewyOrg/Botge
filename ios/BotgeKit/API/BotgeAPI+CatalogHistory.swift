internal import BotgeClientFFI

// swiftformat:disable acronyms

extension BotgeAPI {
  /// The revision written by a confirmed restore. Internal so the golden fixture can decode it.
  struct CatalogRestoreResult: Decodable {
    /// The new current revision.
    let currentRevision: UInt64
  }

  /// Lists saved catalog revisions for a guild administrator.
  ///
  /// - Parameter guild: The Discord server ID.
  /// - Returns: The retained catalog history.
  /// - Throws: ``APIError`` for denied or failed requests.
  public func catalogHistory(guild: String) async throws(APIError) -> CatalogHistory {
    let requestJSON = try CoreBridge
      .encode { try encodeGuildRequest(req: GuildRequest(guildId: guild)) }
    let raw = try await postRaw("catalog/history", jsonBody: requestJSON)
    let response = try CoreBridge.decode(raw, using: parseCatalogHistoryResponse)
    return CoreBridge.catalogHistory(from: response)
  }

  /// Describes what would change if a saved revision were restored.
  ///
  /// - Parameters:
  ///   - revision: The selected older revision.
  ///   - guild: The Discord server ID.
  /// - Returns: The diff and current revision needed to confirm it.
  /// - Throws: ``APIError`` if the request fails or the revision is unavailable.
  public func previewCatalogRestore(revision: UInt64, guild: String)
    async throws(APIError) -> CatalogRestorePreview
  {
    let requestJSON = try CoreBridge.encode {
      try encodePreviewRevisionRequest(
        req: PreviewRevisionRequest(guildId: guild, revision: revision)
      )
    }
    let raw = try await postRaw("catalog/history/preview", jsonBody: requestJSON)
    let preview = try CoreBridge.decode(raw, using: parseCatalogPreview)
    return CoreBridge.catalogRestorePreview(from: preview)
  }

  /// Restores a preview while the guild's catalog remains at its expected revision.
  ///
  /// - Parameters:
  ///   - preview: The administrator's selected preview.
  ///   - guild: The Discord server ID.
  /// - Returns: The new current revision.
  /// - Throws: ``APIError`` if permission changes, the preview is stale, or the request fails.
  public func restoreCatalog(_ preview: CatalogRestorePreview, guild: String)
    async throws(APIError) -> UInt64
  {
    let requestJSON = try CoreBridge.encode {
      try encodeConfirmRestoreRequest(
        req: ConfirmRestoreRequest(
          guildId: guild,
          revision: preview.targetRevision,
          expectedRevision: preview.currentRevision
        )
      )
    }
    let raw = try await postRaw("catalog/history/restore", jsonBody: requestJSON)
    return try CoreBridge.decode(raw, using: parseRestoredCatalogResponse).currentRevision
  }
}

// swiftformat:enable acronyms
