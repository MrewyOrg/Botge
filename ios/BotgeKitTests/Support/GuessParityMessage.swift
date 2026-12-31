import Foundation

struct GuessParityMessage: Codable {
  struct SnapshotPlayer: Codable {
    let id: String
    let score: Int
  }

  struct SharedGuessPayload: Codable {
    let id: String
    let text: String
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
  }

  let type: String
  let state: SnapshotPayload?
  let message: String?
}
