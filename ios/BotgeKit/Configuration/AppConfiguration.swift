public import Foundation
internal import BotgeClientFFI

/// Deployment values compiled into the app bundle from `Config/Botge.xcconfig`.
///
/// The app talks to exactly one Botge deployment. Forks set their own values in a local
/// `Botge.local.xcconfig`; nothing here is entered at run time.
public struct AppConfiguration: Equatable, Sendable {
  /// Info.plist key holding the Botge app API base URL.
  public static let apiBaseURLKey = "BotgeAPIBaseURL"
  /// Info.plist key holding the Discord application ID.
  public static let applicationIDKey = "DiscordApplicationID"

  /// Valid lengths of a Discord snowflake ID.
  static let snowflakeLengths = 17 ... 20
  /// Number of dot-separated octets in an IPv4 address.
  private static let ipv4OctetCount = 4
  /// Loopback, private (RFC 1918) and link-local IPv4 prefixes, apart from `172.16.0.0/12`.
  private static let localIPv4Prefixes = ["10.", "127.", "169.254.", "192.168."]
  /// First octet of the private `172.16.0.0/12` range.
  private static let privateBlockFirstOctet: UInt8 = 172
  /// Second octets of the private `172.16.0.0/12` range.
  private static let privateBlockSecondOctets: ClosedRange<UInt8> = 16 ... 31

  /// Botge app API base URL, for example `https://botge.example.com/botge-api/app/v1`.
  public let apiBaseURL: URL
  /// Discord application (client) ID used for OAuth and the callback URL scheme.
  public let discordApplicationID: String

  /// Validates deployment values.
  ///
  /// The API URL must use HTTPS. Development builds may also use plain HTTP to loopback and local
  /// network hosts; release builds never do, since the URL carries the user's Discord token.
  /// The application ID must be a Discord snowflake: 17 to 20 decimal digits.
  ///
  /// - Parameters:
  ///   - apiBaseURL: The API base URL text.
  ///   - discordApplicationID: The application ID text.
  ///   - allowsLocalHTTP: Whether plain HTTP to a local network host is accepted.
  /// - Throws: ``ConfigurationError`` when a value is missing or malformed.
  public init(
    apiBaseURL: String?,
    discordApplicationID: String?,
    allowsLocalHTTP: Bool
  )
    throws(ConfigurationError)
  {
    let urlText = apiBaseURL?.trimmingCharacters(in: .whitespaces) ?? ""
    guard !urlText.isEmpty else {
      throw .missingAPIBaseURL
    }

    let url = try Self.validatedBaseURL(urlText, allowsLocalHTTP: allowsLocalHTTP)

    let identifier = discordApplicationID?.trimmingCharacters(in: .whitespaces) ?? ""
    guard !identifier.isEmpty else {
      throw .missingApplicationID
    }
    guard Self.isSnowflake(identifier) else {
      throw .invalidApplicationID
    }

    self.apiBaseURL = url
    self.discordApplicationID = identifier
  }

  /// Reads the values that the build wrote into a bundle's Info.plist.
  ///
  /// - Parameters:
  ///   - bundle: The app bundle.
  ///   - allowsLocalHTTP: Whether plain HTTP to a local network host is accepted.
  /// - Throws: ``ConfigurationError`` when a value is missing or malformed.
  public init(bundle: Bundle, allowsLocalHTTP: Bool) throws(ConfigurationError) {
    try self.init(
      apiBaseURL: bundle.object(forInfoDictionaryKey: Self.apiBaseURLKey) as? String,
      discordApplicationID: bundle.object(forInfoDictionaryKey: Self.applicationIDKey) as? String,
      allowsLocalHTTP: allowsLocalHTTP
    )
  }

  /// Whether `text` is a Discord snowflake ID: 17 to 20 ASCII digits.
  ///
  /// - Parameter text: Candidate identifier text.
  /// - Returns: Whether `text` is a canonical snowflake.
  public static func isSnowflake(_ text: String) -> Bool {
    !text.contains(where: \.isWhitespace)
      && (try? validateSnowflake(raw: text, label: "id")) != nil
  }

  /// Whether plain HTTP to `host` stays on this device or the local network.
  ///
  /// Accepts loopback names, `.local` Bonjour names and private or link-local IPv4 addresses:
  /// the hosts that App Transport Security's local networking exception also allows.
  private static func isLocalNetwork(_ host: String) -> Bool {
    if ["localhost", "127.0.0.1", "::1"].contains(host) || host.hasSuffix(".local") {
      return true
    }
    let parts = host.split(separator: ".", omittingEmptySubsequences: false)
    let octets = parts.compactMap { UInt8($0) }
    guard parts.count == ipv4OctetCount, octets.count == ipv4OctetCount else {
      return false
    }

    return localIPv4Prefixes.contains { host.hasPrefix($0) }
      || (octets[0] == privateBlockFirstOctet && privateBlockSecondOctets.contains(octets[1]))
  }

  /// Validates and normalizes `urlText`, allowing plain HTTP only to uncredentialed local hosts
  /// when `allowsLocalHTTP` is enabled.
  ///
  /// - Parameters:
  ///   - urlText: Trimmed non-empty base URL text.
  ///   - allowsLocalHTTP: Whether plain HTTP to a local network host is accepted.
  /// - Returns: The validated base URL.
  /// - Throws: ``ConfigurationError/invalidAPIBaseURL`` when `urlText` is malformed, uses a
  ///   disallowed scheme, carries query/fragment/credentials, or targets a non-local HTTP host.
  private static func validatedBaseURL(
    _ urlText: String,
    allowsLocalHTTP: Bool
  )
    throws(ConfigurationError) -> URL
  {
    // swiftformat:disable acronyms
    if let normalized = try? normalizeApiBaseUrl(raw: urlText, policy: .strict) {
      let parsed = URL(string: normalized.baseUrl)
      // swiftformat:enable acronyms
      if let url = parsed, let host = url.host(), url.user == nil, url.password == nil {
        let isLocal = allowsLocalHTTP && url.scheme == "http" && Self.isLocalNetwork(host)
        if url.scheme == "https" || isLocal {
          return url
        }
      }
    }

    // swiftformat:disable acronyms
    guard allowsLocalHTTP,
          let local = URL(string: urlText),
          local.scheme == "http",
          let host = local.host(),
          Self.isLocalNetwork(host),
          local.user == nil,
          local.password == nil,
          local.query() == nil,
          local.fragment() == nil,
          let normalizedLocal = try? normalizeApiBaseUrl(
            raw: "https://" + String(urlText.dropFirst("http://".count)),
            policy: .strict
          ),
          let normalizedURL = URL(
            string: "http://" + String(normalizedLocal.baseUrl.dropFirst("https://".count))
          )
    else {
      throw .invalidAPIBaseURL
    }

    // swiftformat:enable acronyms

    return normalizedURL
  }
}
