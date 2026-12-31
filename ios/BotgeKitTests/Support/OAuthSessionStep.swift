import Foundation

struct OAuthSessionStep: Decodable {
  private enum CodingKeys: String, CodingKey {
    case accessToken
    case epoch
    case expectedAction
    case expectedApplied
    case expectedEpoch
    case expectedRetry
    case expectedRevokedToken
    case expectedSignedIn
    case expectedToken
    case expectedWaiters
    case expiresAt
    case nowSecs
    case operation = "op"
    case refreshToken
  }

  let operation: String
  let accessToken: String?
  let refreshToken: String?
  let expiresAt: UInt64?
  let nowSecs: UInt64?
  let epoch: UInt64?
  let expectedSignedIn: Bool
  let expectedAction: String?
  let expectedToken: String?
  let expectedEpoch: UInt64?
  let expectedWaiters: UInt64?
  let expectedApplied: Bool
  let expectedRevokedToken: String?
  let expectedRetry: Bool

  init(from decoder: any Decoder) throws {
    let container = try decoder.container(keyedBy: CodingKeys.self)
    operation = try container.decode(String.self, forKey: .operation)
    accessToken = try container.decodeIfPresent(String.self, forKey: .accessToken)
    refreshToken = try container.decodeIfPresent(String.self, forKey: .refreshToken)
    expiresAt = try container.decodeIfPresent(UInt64.self, forKey: .expiresAt)
    nowSecs = try container.decodeIfPresent(UInt64.self, forKey: .nowSecs)
    epoch = try container.decodeIfPresent(UInt64.self, forKey: .epoch)
    expectedSignedIn = try container.decodeIfPresent(Bool.self, forKey: .expectedSignedIn) ?? false
    expectedAction = try container.decodeIfPresent(String.self, forKey: .expectedAction)
    expectedToken = try container.decodeIfPresent(String.self, forKey: .expectedToken)
    expectedEpoch = try container.decodeIfPresent(UInt64.self, forKey: .expectedEpoch)
    expectedWaiters = try container.decodeIfPresent(UInt64.self, forKey: .expectedWaiters)
    expectedApplied = try container.decodeIfPresent(Bool.self, forKey: .expectedApplied) ?? false
    expectedRevokedToken = try container.decodeIfPresent(
      String.self,
      forKey: .expectedRevokedToken
    )
    expectedRetry = try container.decodeIfPresent(Bool.self, forKey: .expectedRetry) ?? false
  }
}
