/// Discord's token endpoint `token_type` field.
struct TokenResponse: Decodable {
  /// JSON keys for ``TokenResponse``.
  enum CodingKeys: String, CodingKey {
    /// Token scheme (`Bearer`).
    case tokenType = "token_type"
  }

  /// OAuth2 token scheme returned by Discord.
  let tokenType: String
}
