import Foundation

struct SyncParityStep: Decodable {
  private enum CodingKeys: String, CodingKey {
    case emoteId
    case epoch
    case expectedApplied
    case expectedChanged
    case expectedDirty
    case expectedEpoch
    case expectedGuild
    case expectedPendingNav
    case expectedSelected
    case expectedSwitched
    case expectedTarget
    case guildId
    case operation = "op"
    case proceedPending
    case results
  }

  let operation: String
  let guildId: String?
  let epoch: UInt64?
  let emoteId: String?
  let results: [SyncBatchResultInput]
  let proceedPending: Bool
  let expectedSwitched: Bool
  let expectedEpoch: UInt64?
  let expectedApplied: Bool
  let expectedChanged: Bool
  let hasExpectedSelected: Bool
  let expectedSelected: [String]
  let expectedDirty: Bool
  let expectedPendingNav: String?
  let expectedTarget: String?
  let expectedGuild: String?

  init(from decoder: any Decoder) throws {
    let container = try decoder.container(keyedBy: CodingKeys.self)
    operation = try container.decode(String.self, forKey: .operation)
    guildId = try container.decodeIfPresent(String.self, forKey: .guildId)
    epoch = try container.decodeIfPresent(UInt64.self, forKey: .epoch)
    emoteId = try container.decodeIfPresent(String.self, forKey: .emoteId)
    results = try container.decodeIfPresent([SyncBatchResultInput].self, forKey: .results) ?? []
    proceedPending = try container.decodeIfPresent(Bool.self, forKey: .proceedPending) ?? false
    expectedSwitched = try container.decodeIfPresent(Bool.self, forKey: .expectedSwitched) ?? false
    expectedEpoch = try container.decodeIfPresent(UInt64.self, forKey: .expectedEpoch)
    expectedApplied = try container.decodeIfPresent(Bool.self, forKey: .expectedApplied) ?? false
    expectedChanged = try container.decodeIfPresent(Bool.self, forKey: .expectedChanged) ?? false
    let decodedSelected = try container.decodeIfPresent([String].self, forKey: .expectedSelected)
    hasExpectedSelected = decodedSelected != nil
    expectedSelected = decodedSelected ?? []
    expectedDirty = try container.decodeIfPresent(Bool.self, forKey: .expectedDirty) ?? false
    expectedPendingNav = try container.decodeIfPresent(String.self, forKey: .expectedPendingNav)
    expectedTarget = try container.decodeIfPresent(String.self, forKey: .expectedTarget)
    expectedGuild = try container.decodeIfPresent(String.self, forKey: .expectedGuild)
  }
}
