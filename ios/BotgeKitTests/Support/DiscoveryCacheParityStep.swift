import Foundation

struct DiscoveryCacheParityStep: Decodable {
  private enum CodingKeys: String, CodingKey {
    case expectedApplied
    case expectedHit
    case expectedIds
    case expectedTicket
    case ids
    case mode
    case nowSecs
    case operation = "op"
    case page
    case pageCount
    case query
    case ticket
  }

  let operation: String
  let ticket: UInt64?
  let mode: String?
  let query: String?
  let page: UInt32?
  let pageCount: UInt32?
  let ids: [String]
  let nowSecs: UInt64?
  let expectedTicket: UInt64?
  let expectedApplied: Bool
  let expectedHit: Bool
  let hasExpectedIDs: Bool
  let expectedIDs: [String]

  init(from decoder: any Decoder) throws {
    let container = try decoder.container(keyedBy: CodingKeys.self)
    operation = try container.decode(String.self, forKey: .operation)
    ticket = try container.decodeIfPresent(UInt64.self, forKey: .ticket)
    mode = try container.decodeIfPresent(String.self, forKey: .mode)
    query = try container.decodeIfPresent(String.self, forKey: .query)
    page = try container.decodeIfPresent(UInt32.self, forKey: .page)
    pageCount = try container.decodeIfPresent(UInt32.self, forKey: .pageCount)
    ids = try container.decodeIfPresent([String].self, forKey: .ids) ?? []
    nowSecs = try container.decodeIfPresent(UInt64.self, forKey: .nowSecs)
    expectedTicket = try container.decodeIfPresent(UInt64.self, forKey: .expectedTicket)
    expectedApplied = try container.decodeIfPresent(Bool.self, forKey: .expectedApplied) ?? false
    expectedHit = try container.decodeIfPresent(Bool.self, forKey: .expectedHit) ?? false
    let decodedIDs = try container.decodeIfPresent([String].self, forKey: .expectedIds)
    hasExpectedIDs = decodedIDs != nil
    expectedIDs = decodedIDs ?? []
  }
}
