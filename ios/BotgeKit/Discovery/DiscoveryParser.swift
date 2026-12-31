internal import BotgeClientFFI
import Foundation

/// Validates 7TV discovery responses through the shared Rust core.
enum DiscoveryParser {
  /// The GraphQL search query the Activity sends.
  static let query = """
  query Discover($query: String, $page: Int!, $perPage: Int!, $sort: Sort!, $filters: Filters, \
  $tags: Tags) { emotes { search(query: $query, page: $page, perPage: $perPage, sort: $sort, \
  filters: $filters, tags: $tags) { pageCount items { id defaultName tags \
  flags { animated nsfw private publicListed defaultZeroWidth } images { url } } } } }
  """
  /// Most tags kept per emote.
  static let maxTags = 32

  /// Decodes and validates one page.
  ///
  /// - Parameter data: The response body.
  /// - Returns: The accepted emotes and the page count.
  /// - Throws: ``APIError/malformedResponse`` when GraphQL reports errors or the page is invalid.
  static func page(from data: Data) throws(APIError) -> DiscoveryPage {
    let raw = try CoreBridge.jsonString(from: data)
    guard let parsed = try? parseSeventvPage(raw: raw, origin: .relativeProxy) else {
      throw .malformedResponse
    }

    return CoreBridge.discoveryPage(from: parsed)
  }

  /// Trimmed, distinct, non-empty tags, at most ``maxTags``.
  ///
  /// - Parameter values: Untrusted tag values.
  /// - Returns: The tags in their original order.
  static func tags(_ values: [String]) -> [String] {
    guard let data = try? JSONEncoder().encode(values),
          let rawJSON = String(bytes: data, encoding: .utf8)
    else {
      return []
    }

    return tags(fromJSON: rawJSON)
  }

  /// Normalizes a JSON array of untrusted tag strings through the shared Rust core.
  ///
  /// - Parameter rawJSON: JSON-encoded array of tag strings.
  /// - Returns: Trimmed, distinct, non-empty tags, or an empty list if malformed.
  static func tags(fromJSON rawJSON: String) -> [String] {
    guard let normalized = try? parseEmoteTags(rawJson: rawJSON) else {
      return []
    }

    return normalized
  }
}
