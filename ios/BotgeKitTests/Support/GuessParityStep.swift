import Foundation

struct GuessParityStep: Decodable {
  private enum CodingKeys: String, CodingKey {
    case expectedConnected
    case expectedDraft
    case expectedGeneration
    case expectedIsPlaying
    case expectedNeedsLeaveConfirmation
    case expectedNotice
    case expectedRetryDelayMs
    case expectedRoom
    case expectedSubmitted
    case expectedWasWrong
    case generation
    case message
    case operation = "op"
    case reason
    case room
    case text
    case userId
  }

  let operation: String
  let room: String?
  let userId: String?
  let generation: UInt64?
  let messageText: String?
  let messagePayload: GuessParityMessage?
  let text: String?
  let reason: String?
  let expectedGeneration: UInt64?
  let hasExpectedConnected: Bool
  let expectedConnected: Bool
  let hasExpectedWasWrong: Bool
  let expectedWasWrong: Bool
  let hasExpectedIsPlaying: Bool
  let expectedIsPlaying: Bool
  let hasExpectedLeaveConfirmation: Bool
  let expectedNeedsLeaveConfirmation: Bool
  let expectedDraft: String?
  let expectedSubmitted: String?
  let expectedNotice: String?
  let expectedRetryDelayMs: UInt64?
  let expectedRoom: String?

  init(from decoder: any Decoder) throws {
    let container = try decoder.container(keyedBy: CodingKeys.self)
    operation = try container.decode(String.self, forKey: .operation)
    room = try container.decodeIfPresent(String.self, forKey: .room)
    userId = try container.decodeIfPresent(String.self, forKey: .userId)
    generation = try container.decodeIfPresent(UInt64.self, forKey: .generation)
    messageText = try? container.decodeIfPresent(String.self, forKey: .message)
    messagePayload = try? container.decodeIfPresent(GuessParityMessage.self, forKey: .message)
    text = try container.decodeIfPresent(String.self, forKey: .text)
    reason = try container.decodeIfPresent(String.self, forKey: .reason)
    expectedGeneration = try container.decodeIfPresent(UInt64.self, forKey: .expectedGeneration)
    let connected = try container.decodeIfPresent(Bool.self, forKey: .expectedConnected)
    hasExpectedConnected = connected != nil
    expectedConnected = connected ?? false
    let wrong = try container.decodeIfPresent(Bool.self, forKey: .expectedWasWrong)
    hasExpectedWasWrong = wrong != nil
    expectedWasWrong = wrong ?? false
    let playing = try container.decodeIfPresent(Bool.self, forKey: .expectedIsPlaying)
    hasExpectedIsPlaying = playing != nil
    expectedIsPlaying = playing ?? false
    let leaveConfirm = try container.decodeIfPresent(
      Bool.self,
      forKey: .expectedNeedsLeaveConfirmation
    )
    hasExpectedLeaveConfirmation = leaveConfirm != nil
    expectedNeedsLeaveConfirmation = leaveConfirm ?? false
    expectedDraft = try container.decodeIfPresent(String.self, forKey: .expectedDraft)
    expectedSubmitted = try container.decodeIfPresent(String.self, forKey: .expectedSubmitted)
    expectedNotice = try container.decodeIfPresent(String.self, forKey: .expectedNotice)
    expectedRetryDelayMs = try container.decodeIfPresent(UInt64.self, forKey: .expectedRetryDelayMs)
    expectedRoom = try container.decodeIfPresent(String.self, forKey: .expectedRoom)
  }
}
