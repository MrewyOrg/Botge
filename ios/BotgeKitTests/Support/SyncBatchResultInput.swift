import Foundation

struct SyncBatchResultInput: Decodable {
  private enum CodingKeys: String, CodingKey {
    case emoteId
    case message
    case succeeded = "ok"
  }

  let emoteId: String
  let succeeded: Bool
  let message: String
}
