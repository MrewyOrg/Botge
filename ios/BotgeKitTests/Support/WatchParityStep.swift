import Foundation

struct WatchParityStep: Decodable {
  private enum CodingKeys: String, CodingKey {
    case expectedDelayMs
    case expectedEffects
    case expectedPhase
    case message
    case operation = "op"
    case ticket
  }

  let operation: String
  let ticket: String?
  let message: String?
  let expectedPhase: String
  let expectedDelayMs: UInt64?
  let expectedEffects: [WatchParityEffect]
}
