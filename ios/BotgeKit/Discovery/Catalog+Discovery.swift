internal import BotgeClientFFI

extension Catalog {
  /// Applies the server's state to a discovered emote.
  ///
  /// An emote the server already has keeps its compose token and shows as added when the server
  /// added it individually. Others compose as `7tv:ID` when the server allows composing
  /// discovered emotes.
  ///
  /// - Parameter discovered: An entry from ``SevenTVDiscovery``.
  /// - Returns: The entry with the server's added state and compose token.
  public func resolving(_ discovered: CatalogEmote) -> CatalogEmote {
    resolving([discovered]).first ?? discovered
  }

  /// Applies the server's state to many discovered emotes, indexing the catalog once.
  ///
  /// - Parameter discovered: Entries from ``SevenTVDiscovery``.
  /// - Returns: The entries in the same order, each as ``resolving(_:)`` returns it.
  public func resolving(_ discovered: [CatalogEmote]) -> [CatalogEmote] {
    let ffiCatalog = emotes.map(CoreBridge.ffiCatalogEmote(from:))
    let withID = discovered.compactMap(CoreBridge.ffiDiscoveryEmote(from:))
    let resolved = resolveDiscoveryAgainstCatalog(
      discovery: withID,
      catalog: ffiCatalog,
      canComposeDiscovery: canComposeDiscovery
    ).map(CoreBridge.catalogEmote(from:))
    var resolvedIndex = 0
    return discovered.map { emote in
      guard emote.sevenTVID != nil, resolvedIndex < resolved.count else {
        return emote
      }

      defer { resolvedIndex += 1 }
      return resolved[resolvedIndex]
    }
  }
}
