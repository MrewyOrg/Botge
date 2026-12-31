import Foundation

struct GuessParityMessage: Codable {
  private enum PlayerKeys: String, CodingKey {
    case id
    case score
  }

  private enum GuessKeys: String, CodingKey {
    case id
    case text
  }

  private enum SnapshotKeys: String, CodingKey {
    case answer
    case guesses
    case hint
    case image
    case notice
    case phase
    case players
    case points
    case remainingMs
    case round
    case roundMs
    case rounds
    case winner
  }

  struct SnapshotPlayer: Codable {
    let id: String
    let score: Int

    func encode(to encoder: any Encoder) throws {
      var container = encoder.container(keyedBy: PlayerKeys.self)
      try container.encode(id, forKey: .id)
      try container.encode(score, forKey: .score)
    }
  }

  struct SharedGuessPayload: Codable {
    let id: String
    let text: String

    func encode(to encoder: any Encoder) throws {
      var container = encoder.container(keyedBy: GuessKeys.self)
      try container.encode(id, forKey: .id)
      try container.encode(text, forKey: .text)
    }
  }

  struct SnapshotPayload: Codable {
    let phase: String
    let round: Int
    let rounds: Int
    let roundMs: Int
    let image: String?
    let remainingMs: Int?
    let hint: String?
    let answer: String?
    let winner: String?
    let points: Int?
    let players: [SnapshotPlayer]
    let guesses: [SharedGuessPayload]
    let notice: String?

    func encode(to encoder: any Encoder) throws {
      var container = encoder.container(keyedBy: SnapshotKeys.self)
      try container.encode(phase, forKey: .phase)
      try container.encode(round, forKey: .round)
      try container.encode(rounds, forKey: .rounds)
      try container.encode(roundMs, forKey: .roundMs)
      try container.encodeIfPresent(image, forKey: .image)
      try container.encodeIfPresent(remainingMs, forKey: .remainingMs)
      try container.encodeIfPresent(hint, forKey: .hint)
      try container.encodeIfPresent(answer, forKey: .answer)
      try container.encodeIfPresent(winner, forKey: .winner)
      try container.encodeIfPresent(points, forKey: .points)
      try container.encode(players, forKey: .players)
      try container.encode(guesses, forKey: .guesses)
      try container.encodeIfPresent(notice, forKey: .notice)
    }
  }

  let type: String
  let state: SnapshotPayload?
  let message: String?
}
