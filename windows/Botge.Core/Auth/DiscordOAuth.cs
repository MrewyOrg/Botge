using System.Net;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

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
public sealed class LoginException : Exception
{
    /// <summary>Creates a failure.</summary>
    /// <param name="failure">The kind of failure.</param>
    /// <param name="detail">An OAuth error code, when Discord sent one.</param>
    public LoginException(LoginFailure failure, string? detail = null)
        : base(detail ?? failure.ToString())
    {
        Failure = failure;
        Detail = detail;
    }

    /// <summary>The kind of failure.</summary>
    public LoginFailure Failure { get; }

    /// <summary>The OAuth error code, when Discord sent one.</summary>
    public string? Detail { get; }

    /// <summary>Whether retrying the same action can succeed.</summary>
    public bool IsRetryable => Failure is LoginFailure.Network;
}

/// <summary>Discord tokens kept in the user's secret store.</summary>
public sealed class OAuthTokens
{
    /// <summary>Creates a token set.</summary>
    /// <param name="accessToken">The bearer token.</param>
    /// <param name="refreshToken">The refresh token, when Discord issued one.</param>
    /// <param name="expiresAt">When the access token expires.</param>
    /// <param name="scope">Granted scopes, space-separated.</param>
    public OAuthTokens(string accessToken, string? refreshToken, DateTimeOffset expiresAt, string scope)
    {
        AccessToken = accessToken;
        RefreshToken = refreshToken;
        ExpiresAt = expiresAt;
        Scope = scope;
    }

    /// <summary>The bearer token sent to Botge.</summary>
    public string AccessToken { get; }

    /// <summary>The refresh token, when Discord issued one.</summary>
    public string? RefreshToken { get; }

    /// <summary>When the access token expires.</summary>
    public DateTimeOffset ExpiresAt { get; }

    /// <summary>Granted scopes, space-separated.</summary>
    public string Scope { get; }

    /// <summary>Whether the access token expires within <paramref name="margin"/> of <paramref name="now"/>.</summary>
    /// <param name="now">The current time.</param>
    /// <param name="margin">How early to renew. The default matches the Activity.</param>
    /// <returns><see langword="true"/> when renewal should run.</returns>
    public bool IsExpiring(DateTimeOffset now, TimeSpan? margin = null) =>
        ExpiresAt - now <= (margin ?? TimeSpan.FromSeconds(30));

    /// <summary>Returns a label that does not include the tokens.</summary>
    /// <returns>The type name.</returns>
    public override string ToString() => nameof(OAuthTokens);
}

/// <summary>Builds Discord OAuth requests for a public client using PKCE and a loopback redirect.</summary>
public sealed class DiscordOAuth
{
    /// <summary>The only scope Botge requests.</summary>
    public const string Scope = "identify";

    /// <summary>The authorization page.</summary>
    public static readonly Uri AuthorizeUrl = new("https://discord.com/oauth2/authorize");

    /// <summary>The token endpoint.</summary>
    public static readonly Uri TokenUrl = new("https://discord.com/api/v10/oauth2/token");

    /// <summary>The revocation endpoint.</summary>
    public static readonly Uri RevokeUrl = new("https://discord.com/api/v10/oauth2/token/revoke");

    /// <summary>Creates a client for one Discord application and redirect.</summary>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <param name="redirectUri">The loopback redirect, such as <c>http://127.0.0.1:4317/callback</c>.</param>
    public DiscordOAuth(string applicationId, Uri redirectUri)
    {
        ApplicationId = applicationId;
        RedirectUri = redirectUri;
    }

    /// <summary>The Discord application ID.</summary>
    public string ApplicationId { get; }

    /// <summary>The redirect URI registered for this login.</summary>
    public Uri RedirectUri { get; }

    /// <summary>Builds the custom-scheme redirect URI used by packaged builds (<c>discord-&lt;id&gt;:/authorize/callback</c>).</summary>
    /// <param name="applicationId">The Discord application ID.</param>
    /// <returns>The protocol redirect URI.</returns>
    public static Uri ProtocolRedirectUri(string applicationId) =>
        new($"discord-{applicationId}:/authorize/callback");

    /// <summary>The authorization page URL opened in the system browser.</summary>
    /// <param name="pkce">The pair whose challenge the URL carries.</param>
    /// <param name="state">A random value the callback must echo.</param>
    /// <returns>The URL.</returns>
    public Uri AuthorizationUrl(Pkce pkce, string state)
    {
        var query = Form([
            ("response_type", "code"),
            ("client_id", ApplicationId),
            ("scope", Scope),
            ("redirect_uri", RedirectUri.AbsoluteUri),
            ("code_challenge", pkce.Challenge),
            ("code_challenge_method", "S256"),
            ("state", state),
        ]);
        return new Uri($"{AuthorizeUrl.AbsoluteUri}?{query}");
    }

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

        var items = ParseQuery(callback.Query);
        if (!items.TryGetValue("state", out var state) || !FixedTimeEquals(state, expectedState))
        {
            throw new LoginException(LoginFailure.StateMismatch);
        }

        if (items.TryGetValue("error", out var error))
        {
            throw new LoginException(LoginFailure.Denied, error);
        }

        if (!items.TryGetValue("code", out var code) || code.Length == 0)
        {
            throw new LoginException(LoginFailure.Malformed);
        }

        return code;
    }

    /// <summary>The form body that exchanges an authorization code.</summary>
    /// <param name="code">The authorization code.</param>
    /// <param name="pkce">The pair whose challenge started the login.</param>
    /// <returns>The form body.</returns>
    public string TokenBody(string code, Pkce pkce) =>
        Form([
            ("client_id", ApplicationId),
            ("grant_type", "authorization_code"),
            ("code", code),
            ("redirect_uri", RedirectUri.AbsoluteUri),
            ("code_verifier", pkce.Verifier),
        ]);

    /// <summary>The form body that renews tokens.</summary>
    /// <param name="refreshToken">The refresh token Discord issued.</param>
    /// <returns>The form body.</returns>
    public string RefreshBody(string refreshToken) =>
        Form([
            ("client_id", ApplicationId),
            ("grant_type", "refresh_token"),
            ("refresh_token", refreshToken),
        ]);

    /// <summary>The form body that revokes an access token.</summary>
    /// <param name="token">The access token.</param>
    /// <returns>The form body.</returns>
    public string RevokeBody(string token) =>
        Form([
            ("client_id", ApplicationId),
            ("token", token),
            ("token_type_hint", "access_token"),
        ]);

    /// <summary>Decodes a token endpoint response.</summary>
    /// <param name="status">The HTTP status code.</param>
    /// <param name="body">The response body.</param>
    /// <param name="now">When the response arrived.</param>
    /// <returns>The issued tokens.</returns>
    /// <exception cref="LoginException">Discord rejected the request or the body is invalid.</exception>
    public static OAuthTokens Tokens(int status, string body, DateTimeOffset now)
    {
        if (status == 429)
        {
            throw new LoginException(LoginFailure.Network);
        }

        if (status is >= 400 and <= 499)
        {
            throw new LoginException(LoginFailure.Rejected);
        }

        if (status is < 200 or > 299)
        {
            throw new LoginException(LoginFailure.Network);
        }

        try
        {
            using var document = JsonDocument.Parse(body);
            var root = document.RootElement;
            if (root.ValueKind != JsonValueKind.Object)
            {
                throw new LoginException(LoginFailure.Malformed);
            }

            var tokenType = root.GetProperty("token_type").GetString();
            var access = root.GetProperty("access_token").GetString();
            var expiresIn = root.GetProperty("expires_in").GetInt32();
            var scope = root.TryGetProperty("scope", out var scopeValue) && scopeValue.ValueKind == JsonValueKind.String
                ? scopeValue.GetString() ?? ""
                : "";
            string? refresh = root.TryGetProperty("refresh_token", out var refreshValue)
                && refreshValue.ValueKind == JsonValueKind.String
                ? refreshValue.GetString()
                : null;
            if (!string.Equals(tokenType, "Bearer", StringComparison.OrdinalIgnoreCase)
                || string.IsNullOrEmpty(access)
                || expiresIn <= 0)
            {
                throw new LoginException(LoginFailure.Malformed);
            }

            return new OAuthTokens(access, refresh, now.AddSeconds(expiresIn), scope);
        }
        catch (LoginException)
        {
            throw;
        }
        catch (JsonException)
        {
            throw new LoginException(LoginFailure.Malformed);
        }
        catch (KeyNotFoundException)
        {
            throw new LoginException(LoginFailure.Malformed);
        }
        catch (InvalidOperationException)
        {
            throw new LoginException(LoginFailure.Malformed);
        }
        catch (FormatException)
        {
            throw new LoginException(LoginFailure.Malformed);
        }
    }

    /// <summary>Encodes ordered fields as <c>application/x-www-form-urlencoded</c>.</summary>
    /// <param name="fields">Names and values, in order.</param>
    /// <returns>The body.</returns>
    public static string Form(IReadOnlyList<(string Name, string Value)> fields) =>
        string.Join('&', fields.Select(static field => $"{Escape(field.Name)}={Escape(field.Value)}"));

    internal static bool FixedTimeEquals(string left, string right) =>
        CryptographicOperations.FixedTimeEquals(Encoding.UTF8.GetBytes(left), Encoding.UTF8.GetBytes(right));

    private bool SameRedirect(Uri callback) =>
        callback.Scheme == RedirectUri.Scheme
        && callback.Host == RedirectUri.Host
        && callback.Port == RedirectUri.Port
        && callback.AbsolutePath.Equals(RedirectUri.AbsolutePath, StringComparison.OrdinalIgnoreCase);

    private static Dictionary<string, string> ParseQuery(string query)
    {
        Dictionary<string, string> items = [with(StringComparer.Ordinal)];
        var text = query.StartsWith('?', StringComparison.Ordinal) ? query[1..] : query;
        if (text.Length == 0)
        {
            return items;
        }

        foreach (var split in text.Split('&').Select(static pair => pair.Split('=', 2)))
        {
            var name = WebUtility.UrlDecode(split[0]);
            var value = split.Length == 2 ? WebUtility.UrlDecode(split[1]) : "";
            items[name] = value;
        }

        return items;
    }

    private static string Escape(string text) => Uri.EscapeDataString(text);
}
