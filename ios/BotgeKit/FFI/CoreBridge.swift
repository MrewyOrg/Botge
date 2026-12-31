internal import BotgeClientFFI
import Foundation

// swiftformat:disable acronyms

/// Converts between `BotgeKit`'s public Swift types and `BotgeClientFFI`'s UniFFI bindings.
enum CoreBridge {
  /// Converts a UTF-8 JSON payload to a Swift string.
  ///
  /// - Parameter data: Raw JSON bytes.
  /// - Returns: The UTF-8 string.
  /// - Throws: ``APIError/malformedResponse`` when the bytes are not valid UTF-8.
  static func jsonString(from data: Data) throws(APIError) -> String {
    guard let raw = String(bytes: data, encoding: .utf8) else {
      throw .malformedResponse
    }

    return raw
  }

  /// Runs a throwing FFI encoder and maps failures to ``APIError/malformedResponse``.
  ///
  /// - Parameter block: Closure invoking a UniFFI encoder function.
  /// - Returns: The serialized JSON string.
  /// - Throws: ``APIError/malformedResponse`` when encoding fails.
  static func encode(_ block: () throws -> String) throws(APIError) -> String {
    do {
      return try block()
    } catch {
      throw .malformedResponse
    }
  }

  /// Runs a throwing FFI decoder on `raw` and maps failures to ``APIError/malformedResponse``.
  ///
  /// - Parameters:
  ///   - raw: JSON response text.
  ///   - parse: UniFFI parser function.
  /// - Returns: The decoded value.
  /// - Throws: ``APIError/malformedResponse`` when decoding fails.
  static func decode<Value>(_ raw: String, using parse: (String) throws -> Value)
    throws(APIError) -> Value
  {
    do {
      return try parse(raw)
    } catch {
      throw .malformedResponse
    }
  }

  /// Maps an FFI `SharedGuild` record to `BotgeKit`'s ``SharedGuild``.
  ///
  /// - Parameter guild: The FFI guild record.
  /// - Returns: The mapped guild.
  static func sharedGuild(from guild: BotgeClientFFI.SharedGuild) -> SharedGuild {
    SharedGuild(
      id: guild.id,
      name: guild.name,
      icon: guild.icon.flatMap(URL.init(string:)),
      isAdministrator: guild.administrator
    )
  }

  /// Maps an FFI `CatalogPage` record to `BotgeKit`'s ``Catalog``.
  ///
  /// - Parameter page: The FFI catalog page.
  /// - Returns: The mapped catalog.
  static func catalog(from page: BotgeClientFFI.CatalogPage) -> Catalog {
    Catalog(
      emotes: page.emotes.map(catalogEmote(from:)),
      canManageEmotes: page.canManageEmotes,
      canComposeDiscovery: page.canComposeDiscovery
    )
  }

  /// Maps an FFI `CatalogEmote` record to `BotgeKit`'s ``CatalogEmote``.
  ///
  /// - Parameter emote: The FFI emote record.
  /// - Returns: The mapped catalog emote.
  static func catalogEmote(from emote: BotgeClientFFI.CatalogEmote) -> CatalogEmote {
    CatalogEmote(
      name: emote.name,
      source: EmoteSource(rawValue: emote.source) ?? .sevenTV,
      image: emote.image,
      isAnimated: emote.animated,
      isOverlay: emote.overlaying,
      tags: emote.tags,
      isAdded: emote.added,
      composeToken: emote.composeToken,
      sevenTVID: emote.sevenTvId,
      preview: emote.preview
    )
  }

  /// Maps `BotgeKit`'s ``CatalogEmote`` to an FFI `CatalogEmote` record.
  ///
  /// - Parameter emote: The Swift catalog emote.
  /// - Returns: The FFI catalog emote.
  static func ffiCatalogEmote(from emote: CatalogEmote) -> BotgeClientFFI.CatalogEmote {
    BotgeClientFFI.CatalogEmote(
      name: emote.name,
      source: emote.source.rawValue,
      image: emote.image,
      preview: emote.preview,
      animated: emote.isAnimated,
      overlaying: emote.isOverlay,
      tags: emote.tags,
      added: emote.isAdded,
      sevenTvId: emote.sevenTVID,
      composeToken: emote.composeToken
    )
  }

  /// Maps `BotgeKit`'s ``EmoteAction`` to FFI `EmoteAction`.
  ///
  /// - Parameter action: The Swift batch action.
  /// - Returns: The FFI batch action.
  static func ffiEmoteAction(from action: EmoteAction) -> BotgeClientFFI.EmoteAction {
    switch action {
    case .add:
      .add

    case .remove:
      .remove
    }
  }

  /// Maps an FFI `EmoteChange` record to `BotgeKit`'s ``EmoteChange``.
  ///
  /// - Parameter change: The FFI batch item outcome.
  /// - Returns: The mapped item outcome.
  static func emoteChange(from change: BotgeClientFFI.EmoteChange) -> EmoteChange {
    EmoteChange(emoteID: change.emoteId, succeeded: change.ok, message: change.message)
  }

  /// Maps an FFI `VoiceSettingsResponse` record to `BotgeKit`'s ``VoiceOptions``.
  ///
  /// - Parameter response: The FFI voice response.
  /// - Returns: The mapped voice options.
  static func voiceOptions(from response: BotgeClientFFI.VoiceSettingsResponse) -> VoiceOptions {
    VoiceOptions(
      settings: VoiceSettings(
        channelID: response.voice.channelId,
        isStatusEnabled: response.voice.statusEnabled,
        status: response.voice.statusEmoji
      ),
      channels: response.channels.map { VoiceChannel(id: $0.id, name: $0.name) }
    )
  }

  /// Maps `BotgeKit`'s ``VoiceSettings`` to FFI `VoiceSettings`.
  ///
  /// - Parameter settings: The Swift voice settings.
  /// - Returns: The FFI voice settings.
  static func ffiVoiceSettings(from settings: VoiceSettings) -> BotgeClientFFI.VoiceSettings {
    BotgeClientFFI.VoiceSettings(
      channelId: settings.channelID,
      statusEnabled: settings.isStatusEnabled,
      statusEmoji: settings.status
    )
  }

  /// Maps an FFI `EmoteSettingsResponse` record to `BotgeKit`'s ``EmotePolicyOptions``.
  ///
  /// - Parameter response: The FFI emote settings response.
  /// - Returns: The mapped emote policy options.
  static func emotePolicyOptions(from response: BotgeClientFFI.EmoteSettingsResponse)
    -> EmotePolicyOptions
  {
    EmotePolicyOptions(
      policy: EmotePolicy(
        sevenTVSet: response.sevenTvSet,
        allowsEveryone: response.allowEveryone,
        allowedRoleIDs: response.allowedRoles
      ),
      roles: response.roles.map { GuildRole(id: $0.id, name: $0.name) }
    )
  }

  /// Maps `BotgeKit`'s ``EmotePolicy`` to FFI `GuildEmotesPayload`.
  ///
  /// - Parameter policy: The Swift emote policy.
  /// - Returns: The FFI guild emotes payload.
  static func ffiEmotesPayload(from policy: EmotePolicy) -> BotgeClientFFI.GuildEmotesPayload {
    BotgeClientFFI.GuildEmotesPayload(
      sevenTvSet: policy.sevenTVSet,
      allowEveryone: policy.allowsEveryone,
      allowedRoles: policy.allowedRoleIDs
    )
  }

  /// Maps an FFI `GuildEmotesPayload` record to `BotgeKit`'s ``EmotePolicy``.
  ///
  /// - Parameter payload: The FFI guild emotes payload.
  /// - Returns: The mapped emote policy.
  static func emotePolicy(from payload: BotgeClientFFI.GuildEmotesPayload) -> EmotePolicy {
    EmotePolicy(
      sevenTVSet: payload.sevenTvSet,
      allowsEveryone: payload.allowEveryone,
      allowedRoleIDs: payload.allowedRoles
    )
  }

  /// Maps an FFI `CatalogHistoryResponse` record to `BotgeKit`'s ``CatalogHistory``.
  ///
  /// - Parameter response: The FFI catalog history response.
  /// - Returns: The mapped catalog history.
  static func catalogHistory(from response: BotgeClientFFI.CatalogHistoryResponse)
    -> CatalogHistory
  {
    CatalogHistory(
      currentRevision: response.currentRevision,
      revisions: response.revisions.map(catalogRevision(from:))
    )
  }

  /// Maps an FFI `CatalogRevision` record to `BotgeKit`'s ``CatalogRevision``.
  ///
  /// - Parameter revision: The FFI revision record.
  /// - Returns: The mapped catalog revision.
  static func catalogRevision(from revision: BotgeClientFFI.CatalogRevision) -> CatalogRevision {
    let edit =
      switch revision.edit {
      case .baseline:
        CatalogRevision.Edit(type: "baseline", revision: nil, name: nil)

      case let .added(_, name):
        CatalogRevision.Edit(type: "added", revision: nil, name: name)

      case let .removed(_, name):
        CatalogRevision.Edit(type: "removed", revision: nil, name: name)

      case .settings:
        CatalogRevision.Edit(type: "settings", revision: nil, name: nil)

      case let .restored(target):
        CatalogRevision.Edit(type: "restored", revision: target, name: nil)

      case .unknown:
        CatalogRevision.Edit(type: "unknown", revision: nil, name: nil)
      }
    return CatalogRevision(
      revision: revision.revision,
      recordedAt: revision.recordedAt,
      actorID: revision.actorId,
      edit: edit
    )
  }

  /// Maps an FFI `CatalogPreview` record to `BotgeKit`'s ``CatalogRestorePreview``.
  ///
  /// - Parameter preview: The FFI restore preview.
  /// - Returns: The mapped restore preview.
  static func catalogRestorePreview(from preview: BotgeClientFFI.CatalogPreview)
    -> CatalogRestorePreview
  {
    CatalogRestorePreview(
      currentRevision: preview.currentRevision,
      targetRevision: preview.targetRevision,
      added: preview.added,
      removed: preview.removed,
      updated: preview.updated,
      orderChanged: preview.orderChanged,
      currentSettings: emotePolicy(from: preview.currentSettings),
      restoredSettings: emotePolicy(from: preview.restoredSettings)
    )
  }

  /// Maps an FFI `OAuthTokens` record to `BotgeKit`'s ``OAuthTokens``.
  ///
  /// - Parameter tokens: The FFI token bundle.
  /// - Returns: The mapped token bundle.
  static func oauthTokens(from tokens: BotgeClientFFI.OAuthTokens) -> OAuthTokens {
    OAuthTokens(
      accessToken: tokens.accessToken,
      refreshToken: tokens.refreshToken,
      expiresAt: Date(timeIntervalSince1970: TimeInterval(tokens.expiresAt)),
      scope: tokens.scope
    )
  }

  /// Maps `BotgeKit`'s ``OAuthTokens`` to an FFI `OAuthTokens` record.
  ///
  /// - Parameter tokens: The Swift token bundle.
  /// - Returns: The FFI token bundle.
  static func ffiOAuthTokens(from tokens: OAuthTokens) -> BotgeClientFFI.OAuthTokens {
    BotgeClientFFI.OAuthTokens(
      accessToken: tokens.accessToken,
      refreshToken: tokens.refreshToken,
      expiresAt: UInt64(max(0, tokens.expiresAt.timeIntervalSince1970)),
      scope: tokens.scope
    )
  }
}

// swiftformat:enable acronyms
