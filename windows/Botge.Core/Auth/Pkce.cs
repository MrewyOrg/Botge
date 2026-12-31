using System.Security.Cryptography;
using System.Text;

namespace Botge.Auth;

/// <summary>A Proof Key for Code Exchange pair using the S256 method.</summary>
public sealed class Pkce
{
    private Pkce(string verifier, string challenge)
    {
        Verifier = verifier;
        Challenge = challenge;
    }

    /// <summary>The secret verifier sent only to the token endpoint.</summary>
    public string Verifier { get; }

    /// <summary>The S256 challenge sent with the authorization request.</summary>
    public string Challenge { get; }

    /// <summary>Creates a pair from 32 bytes of a cryptographic generator.</summary>
    /// <returns>A new pair.</returns>
    public static Pkce Create() => FromVerifier(Token());

    /// <summary>Derives the challenge for a known verifier.</summary>
    /// <param name="verifier">The secret verifier.</param>
    /// <returns>The pair.</returns>
    public static Pkce FromVerifier(string verifier)
    {
        Span<byte> hash = stackalloc byte[SHA256.HashSizeInBytes];
        _ = SHA256.HashData(Encoding.ASCII.GetBytes(verifier), hash);
        return new Pkce(verifier, Base64Url(hash));
    }

    /// <summary>Returns 32 random bytes as unpadded base64url, also used for OAuth state.</summary>
    /// <returns>The token.</returns>
    public static string Token() => Base64Url(RandomNumberGenerator.GetBytes(32));

    /// <summary>Encodes bytes as unpadded base64url.</summary>
    /// <param name="bytes">The bytes.</param>
    /// <returns>The encoded text.</returns>
    public static string Base64Url(ReadOnlySpan<byte> bytes) =>
        uniffi.botge_client_uniffi.BotgeClientUniffiMethods.Base64urlNoPad(bytes.ToArray());
}
