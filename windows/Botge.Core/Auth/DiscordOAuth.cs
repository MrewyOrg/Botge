using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Auth;

/// <summary>Why Discord login or token renewal failed.</summary>
public enum LoginFailure
{
    /// <summary>The user closed the browser.</summary>
    Cancelled,

    /// <summary>Discord returned an OAuth error.</summary>
    Denied,

    /// <summary>The callback or token response was missing required values.</summary>
    Malformed,

    /// <summary>The network request failed before Discord answered.</summary>
    Network,

    /// <summary>Discord rejected the code or refresh token.</summary>
    Rejected,

    /// <summary>The callback state did not match the request.</summary>
    StateMismatch,
}

/// <summary>A login or renewal failure.</summary>
/// <param name="failure">The kind of failure.</param>
/// <param name="detail">An OAuth error code, when Discord sent one.</param>
public sealed class LoginException(LoginFailure failure, string? detail = null) : Exception(detail ?? failure.ToString())
{
    /// <summary>The kind of failure.</summary>
    public LoginFailure Failure { get; } = failure;

    /// <summary>The OAuth error code, when Discord sent one.</summary>
    public string? Detail { get; } = detail;

    /// <summary>Whether retrying the same action can succeed.</summary>
    public bool IsRetryable => Failure is LoginFailure.Network;
}

/// <summary>Discord tokens kept in the user's secret store.</summary>
/// <param name="accessToken">The bearer token.</param>
/// <param name="refreshToken">The refresh token, when Discord issued one.</param>
/// <param name="expiresAt">When the access token expires.</param>
/// <param name="scope">Granted scopes, space-separated.</param>
public sealed class OAuthTokens(string accessToken, string? refreshToken, DateTimeOffset expiresAt, string scope)
{
    /// <summary>The bearer token sent to Botge.</summary>
    public string AccessToken { get; } = accessToken;

    /// <summary>The refresh token, when Discord issued one.</summary>
    public string? RefreshToken { get; } = refreshToken;

    /// <summary>When the access token expires.</summary>
    public DateTimeOffset ExpiresAt { get; } = expiresAt;

    /// <summary>Granted scopes, space-separated.</summary>
    public string Scope { get; } = scope;

    /// <summary>Whether the access token expires within <paramref name="margin"/> of <paramref name="now"/>.</summary>
    /// <param name="now">The current time.</param>
    /// <param name="margin">How early to renew. The default matches the Activity.</param>
    /// <returns><see langword="true"/> when renewal should run.</returns>
    public bool IsExpiring(DateTimeOffset now, TimeSpan? margin = null)
    {
        var nowSecs = now.ToUnixTimeSeconds();
        var expSecs = ExpiresAt.ToUnixTimeSeconds();
        var marginSecs = (ulong)Math.Max(0L, (long)(margin ?? TimeSpan.FromSeconds(30)).TotalSeconds);
        return nowSecs >= 0 && expSecs >= 0
            ? Ffi.BotgeClientUniffiMethods.IsTokenExpiring((ulong)expSecs, (ulong)nowSecs, marginSecs)
            : Ffi.BotgeClientUniffiMethods.IsTokenExpiring(
                expSecs > nowSecs ? (ulong)(expSecs - nowSecs) : 0UL,
                0UL,
                marginSecs);
    }

    /// <summary>Returns a label that does not include the tokens.</summary>
    /// <returns>The type name.</returns>
    public override string ToString() => nameof(OAuthTokens);
}

/// <summary>Builds Discord OAuth requests for a public client using PKCE and a loopback redirect.</summary>
/// <param name="applicationId">The Discord application ID.</param>
/// <param name="redirectUri">The loopback redirect, such as <c>http://127.0.0.1:4317/callback</c>.</param>
public sealed class DiscordOAuth(string applicationId, Uri redirectUri)
{
    /// <summary>The only scope Botge requests.</summary>
    public const string Scope = "identify";

    /// <summary>The authorization page.</summary>
    public static readonly Uri AuthorizeUrl = new("https://discord.com/oauth2/authorize");

    /// <summary>The token endpoint.</summary>
    public static readonly Uri TokenUrl = new("https://discord.com/api/v10/oauth2/token");

    /// <summary>The revocation endpoint.</summary>
    public static readonly Uri RevokeUrl = new("https://discord.com/api/v10/oauth2/token/revoke");

    /// <summary>The Discord application ID.</summary>
    public string ApplicationId { get; } = applicationId;

    /// <summary>The redirect URI registered for this login.</summary>
    public Uri RedirectUri { get; } = redirectUri;

    /// <summary>Builds the custom-scheme redirect URI used by packaged builds (<c>discord-&lt;id&gt;:/authorize/callback</c>).</summary>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <returns>The protocol redirect URI.</returns>
    public static Uri ProtocolRedirectUri(string applicationId) =>
        new($"discord-{applicationId}:/authorize/callback");

    /// <summary>The authorization page URL opened in the system browser.</summary>
    /// <param name="pkce">The pair whose challenge the URL carries.</param>
    /// <param name="state">A random value the callback must echo.</param>
    /// <returns>The URL.</returns>
    public Uri AuthorizationUrl(Pkce pkce, string state) =>
        new(Ffi.BotgeClientUniffiMethods.BuildAuthorizeUrl(
            AuthorizeUrl.AbsoluteUri,
            ApplicationId,
            RedirectUri.AbsoluteUri,
            pkce.Challenge,
            state));

    /// <summary>Reads the authorization code from Discord's loopback redirect.</summary>
    /// <param name="callback">The URL Discord redirected to.</param>
    /// <param name="expectedState">The state sent with the request.</param>
    /// <returns>The authorization code.</returns>
    /// <exception cref="LoginException">The callback is not this redirect, the state differs, or Discord denied it.</exception>
    public string AuthorizationCode(Uri callback, string expectedState)
    {
        if (!SameRedirect(callback))
        {
            throw new LoginException(LoginFailure.Malformed);
        }

        try
        {
            return Ffi.BotgeClientUniffiMethods.ValidateOauthCallback(callback.AbsoluteUri, expectedState);
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToLoginException(exception);
        }
    }

    /// <summary>The form body that exchanges an authorization code.</summary>
    /// <param name="code">The authorization code.</param>
    /// <param name="pkce">The pair whose challenge started the login.</param>
    /// <returns>The form body.</returns>
    public string TokenBody(string code, Pkce pkce) =>
        FormPairs(Ffi.BotgeClientUniffiMethods.BuildTokenExchangeForm(
            ApplicationId,
            code,
            RedirectUri.AbsoluteUri,
            pkce.Verifier));

    /// <summary>The form body that renews tokens.</summary>
    /// <param name="refreshToken">The refresh token Discord issued.</param>
    /// <returns>The form body.</returns>
    public string RefreshBody(string refreshToken) =>
        FormPairs(Ffi.BotgeClientUniffiMethods.BuildRefreshForm(ApplicationId, refreshToken));

    /// <summary>The form body that revokes an access token.</summary>
    /// <param name="token">The access token.</param>
    /// <returns>The form body.</returns>
    public string RevokeBody(string token) =>
        FormPairs(Ffi.BotgeClientUniffiMethods.BuildRevokeForm(ApplicationId, token));

    /// <summary>Decodes a token endpoint response.</summary>
    /// <param name="status">The HTTP status code.</param>
    /// <param name="body">The response body.</param>
    /// <param name="now">When the response arrived.</param>
    /// <returns>The issued tokens.</returns>
    /// <exception cref="LoginException">Discord rejected the request or the body is invalid.</exception>
    public static OAuthTokens Tokens(int status, string body, DateTimeOffset now)
    {
        if (status is >= 200 and <= 299)
        {
            try
            {
                using var document = System.Text.Json.JsonDocument.Parse(body);
                if (document.RootElement.ValueKind == System.Text.Json.JsonValueKind.Object
                    && (!document.RootElement.TryGetProperty("token_type", out var tokenType)
                        || tokenType.ValueKind != System.Text.Json.JsonValueKind.String
                        || !string.Equals(tokenType.GetString(), "Bearer", StringComparison.OrdinalIgnoreCase)))
                {
                    throw new LoginException(LoginFailure.Malformed);
                }
            }
            catch (System.Text.Json.JsonException)
            {
                throw new LoginException(LoginFailure.Malformed);
            }
        }

        try
        {
            var nowSecs = now.ToUnixTimeSeconds();
            var parsed = Ffi.BotgeClientUniffiMethods.ParseDiscordTokenResponse(
                checked((ushort)status),
                body,
                (ulong)Math.Max(0L, nowSecs));
            var result = CoreBridge.FromFfi(parsed);
            if (nowSecs < 0)
            {
                result = new OAuthTokens(
                    result.AccessToken,
                    result.RefreshToken,
                    now.AddSeconds(parsed.ExpiresAt),
                    result.Scope);
            }

            return result;
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToLoginException(exception);
        }
    }

    /// <summary>Encodes ordered fields as <c>application/x-www-form-urlencoded</c>.</summary>
    /// <param name="fields">Names and values, in order.</param>
    /// <returns>The body.</returns>
    public static string Form(IReadOnlyList<(string Name, string Value)> fields) =>
        string.Join('&', fields.Select(static field => $"{Escape(field.Name)}={Escape(field.Value)}"));

    internal static bool FixedTimeEquals(string left, string right) =>
        Ffi.BotgeClientUniffiMethods.ConstantTimeEq(left, right);

    private bool SameRedirect(Uri callback) =>
        callback.Scheme == RedirectUri.Scheme
        && callback.Host == RedirectUri.Host
        && callback.Port == RedirectUri.Port
        && callback.AbsolutePath.Equals(RedirectUri.AbsolutePath, StringComparison.OrdinalIgnoreCase);

    private static string FormPairs(Ffi.FormPair[] pairs) =>
        Form([.. pairs.Select(static pair => (pair.Key, pair.Value))]);

    private static string Escape(string text) => Uri.EscapeDataString(text);
}
