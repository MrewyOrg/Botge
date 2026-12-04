import BotgeKit
import Foundation
import Testing

@MainActor
struct TextPasteboardTests {
  @Test
  func `copied text replaces the previous text`() throws {
    let pasteboard = try #require(TextPasteboard.named("BotgeKitTests.\(UUID().uuidString)"))
    defer { pasteboard.release() }
    pasteboard.copy("catJAM")
    #expect(pasteboard.text == "catJAM")
    pasteboard.copy("PepeLaugh")
    #expect(pasteboard.text == "PepeLaugh")
  }

  @Test
  func `named pasteboards stay apart from each other`() throws {
    let first = try #require(TextPasteboard.named("BotgeKitTests.\(UUID().uuidString)"))
    let second = try #require(TextPasteboard.named("BotgeKitTests.\(UUID().uuidString)"))
    defer {
      first.release()
      second.release()
    }
    first.copy("OMEGALUL")
    #expect(second.text == nil)
  }
}
