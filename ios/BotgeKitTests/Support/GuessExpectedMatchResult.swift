import Foundation

struct GuessExpectedMatchResult: Decodable {
  private enum CodingKeys: String, CodingKey {
    case kind
    case playerID = "player_id"
  }

  let kind: String
  let playerID: String?
}
