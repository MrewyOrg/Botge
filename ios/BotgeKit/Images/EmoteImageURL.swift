public import Foundation
internal import BotgeClientFFI

/// Maps catalog image paths such as `/7tv-cdn/emote/ID/2x.webp` to provider CDN URLs.
///
/// The Activity loads these paths through Discord's URL mapping. The app requests the 7TV CDN
/// directly and accepts only that catalog prefix.
public enum EmoteImageURL {
  /// The CDN origin prefix stripped when turning a resolved URL back into a catalog path.
  private static let cdnOrigin = "https://cdn.7tv.app"

  /// Resolves a catalog path to its provider URL, or `nil` when the path is not allowlisted.
  ///
  /// - Parameter path: A catalog image path.
  /// - Returns: The provider URL, or `nil`.
  public static func url(for path: String) -> URL? {
    // swiftformat:disable:next acronyms
    resolveCdnImageUrl(path: path, policy: .preserveExtension, animated: false)
      .flatMap(URL.init(string:))
  }

  /// The catalog path in the format the app loads: GIF for animated 7TV emotes, else PNG.
  ///
  /// 7TV publishes animated emotes as GIF and still ones as PNG next to WebP and AVIF. In Lockdown
  /// Mode ImageIO decodes WebP roughly twenty times slower than GIF, so the app avoids it.
  ///
  /// - Parameters:
  ///   - path: A catalog image path such as `/7tv-cdn/emote/ID/2x.webp`.
  ///   - isAnimated: Whether the provider advertises an animation.
  /// - Returns: The path to load.
  public static func loadPath(for path: String, isAnimated: Bool) -> String {
    guard path.hasPrefix("/\(EmoteSource.sevenTV.pathPrefix)-cdn/") else {
      return path
    }

    // swiftformat:disable:next acronyms
    let resolved = resolveCdnImageUrl(path: path, policy: .forceGifOrPng, animated: isAnimated)
    if let resolved, resolved.hasPrefix(Self.cdnOrigin) {
      return "/\(EmoteSource.sevenTV.pathPrefix)-cdn"
        + String(resolved.dropFirst(cdnOrigin.count))
    }

    let parts = path.split(separator: "?", maxSplits: 1, omittingEmptySubsequences: false)
    let base = URL(filePath: String(parts[0]), directoryHint: .notDirectory)
      .deletingPathExtension()
      .path(percentEncoded: false)
    let query = parts.count > 1 ? "?" + parts[1] : ""
    return base + (isAnimated ? ".gif" : ".png") + query
  }

  /// The URL the app downloads for a load path.
  ///
  /// The path is requested as is, unless it names AVIF, which the app never requests.
  ///
  /// - Parameter path: A path from ``loadPath(for:isAnimated:)``.
  /// - Returns: The URL to download, or `nil` when the path is refused.
  public static func requestURL(for path: String) -> URL? {
    guard let url = url(for: path), url.pathExtension.lowercased() != "avif" else {
      return nil
    }

    return url
  }
}
