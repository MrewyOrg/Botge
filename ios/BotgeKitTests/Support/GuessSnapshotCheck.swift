import Foundation

struct GuessSnapshotCheck: Decodable {
  private enum CodingKeys: String, CodingKey {
    case blurLengthSecs
    case blurRemainingSecs
    case expectedBlur
    case expectedIsPlaying
    case expectedMatchResult
    case expectedRank
    case snapshot
    case userID = "userId"
  }

  let snapshot: GuessParityMessage.SnapshotPayload
  let userID: String
  let expectedIsPlaying: Bool
  let expectedMatchResult: GuessExpectedMatchResult
  let expectedRank: Int?
  let blurRemainingSecs: Double
  let blurLengthSecs: Double
  let expectedBlur: Double
}
