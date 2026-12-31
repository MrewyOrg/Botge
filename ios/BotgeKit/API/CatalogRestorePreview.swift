/// The impact of restoring a particular revision.
public struct CatalogRestorePreview: Decodable, Sendable {
  /// The revision that must still be current when the restore is confirmed.
  public let currentRevision: UInt64
  /// The revision selected for restoration.
  public let targetRevision: UInt64
  /// Names of emotes to add.
  public let added: [String]
  /// Names of emotes to remove.
  public let removed: [String]
  /// Names of emotes with changed details.
  public let updated: [String]
  /// Whether the precedence of retained emotes changes.
  public let orderChanged: Bool
  /// The current saved policy.
  public let currentSettings: EmotePolicy
  /// The policy selected for restoration.
  public let restoredSettings: EmotePolicy

  /// Whether confirming this preview would change the catalog.
  public var hasChanges: Bool {
    !added.isEmpty || !removed.isEmpty || !updated.isEmpty || orderChanged
      || currentSettings != restoredSettings
  }

  /// Creates a restore preview from decoded FFI fields.
  ///
  /// - Parameters:
  ///   - currentRevision: The current guild revision.
  ///   - targetRevision: The revision selected for restoration.
  ///   - added: Names of emotes to add.
  ///   - removed: Names of emotes to remove.
  ///   - updated: Names of emotes with changed details.
  ///   - orderChanged: Whether emote precedence changes.
  ///   - currentSettings: The current saved policy.
  ///   - restoredSettings: The policy selected for restoration.
  init(
    currentRevision: UInt64,
    targetRevision: UInt64,
    added: [String],
    removed: [String],
    updated: [String],
    orderChanged: Bool,
    currentSettings: EmotePolicy,
    restoredSettings: EmotePolicy
  ) {
    self.currentRevision = currentRevision
    self.targetRevision = targetRevision
    self.added = added
    self.removed = removed
    self.updated = updated
    self.orderChanged = orderChanged
    self.currentSettings = currentSettings
    self.restoredSettings = restoredSettings
  }
}
