using System.Globalization;
using System.Net;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Configuration;

/// <summary>Why a compiled-in deployment value cannot be used.</summary>
public enum ConfigurationFailure
{
    /// <summary>The API base URL is empty.</summary>
    MissingApiBaseUrl,

    /// <summary>The API base URL is not an accepted absolute URL.</summary>
    InvalidApiBaseUrl,

    /// <summary>The Discord application ID is empty.</summary>
    MissingApplicationId,

    /// <summary>The Discord application ID is not a snowflake.</summary>
    InvalidApplicationId,

    /// <summary>The loopback port is not between 1 and 65535.</summary>
    InvalidRedirectPort,
}

/// <summary>A compiled-in deployment value is missing or malformed.</summary>
/// <param name="failure">Which value failed.</param>
public sealed class ConfigurationException(ConfigurationFailure failure) : Exception(MessageFor(failure))
{
    /// <summary>Which value failed.</summary>
    public ConfigurationFailure Failure { get; } = failure;

    /// <summary>The sentence the configuration screen shows.</summary>
    /// <param name="failure">Which value failed.</param>
    /// <returns>The sentence.</returns>
    public static string MessageFor(ConfigurationFailure failure) =>
        failure switch
        {
            ConfigurationFailure.MissingApiBaseUrl => "Set apiBaseUrl in botge.local.json.",
            ConfigurationFailure.InvalidApiBaseUrl =>
                "The Botge API base URL must be an https URL without a query or fragment.",
            ConfigurationFailure.MissingApplicationId => "Set discordApplicationId in botge.local.json.",
            ConfigurationFailure.InvalidApplicationId =>
                "The Discord application ID must be 17 to 20 digits.",
            ConfigurationFailure.InvalidRedirectPort => "The loopback port must be between 1 and 65535.",
            _ => throw new ArgumentOutOfRangeException(nameof(failure), failure, "Unknown configuration failure."),
        };
}

/// <summary>The one Botge deployment this build talks to.</summary>
public sealed record AppConfiguration
{
    private static readonly IPNetwork[] LocalNetworks =
    [
        IPNetwork.Parse("10.0.0.0/8"),
        IPNetwork.Parse("127.0.0.0/8"),
        IPNetwork.Parse("169.254.0.0/16"),
        IPNetwork.Parse("172.16.0.0/12"),
        IPNetwork.Parse("192.168.0.0/16"),
        IPNetwork.Parse("fc00::/7"),
        IPNetwork.Parse("fe80::/10"),
    ];

    /// <summary>Creates a validated configuration.</summary>
    /// <param name="apiBaseUrl">The app API base URL, such as <c>https://botge.example.com/botge-api/app/v1</c>.</param>
    /// <param name="discordApplicationId">The Discord application ID.</param>
    /// <param name="redirectPort">A fixed loopback port, or <see langword="null"/> for an ephemeral port.</param>
    private AppConfiguration(Uri apiBaseUrl, string discordApplicationId, int? redirectPort)
    {
        ApiBaseUrl = apiBaseUrl;
        DiscordApplicationId = discordApplicationId;
        RedirectPort = redirectPort;
    }

    /// <summary>The app API base URL.</summary>
    public Uri ApiBaseUrl { get; }

    /// <summary>The Discord application ID.</summary>
    public string DiscordApplicationId { get; }

    /// <summary>A fixed OAuth loopback port, when the operator pinned one.</summary>
    public int? RedirectPort { get; }

    /// <summary>Validates deployment values.</summary>
    /// <param name="apiBaseUrl">The API base URL text.</param>
    /// <param name="discordApplicationId">The application ID text.</param>
    /// <param name="allowsLocalHttp">Whether plain HTTP to a local host is accepted.</param>
    /// <param name="redirectPort">A fixed loopback port, or empty for an ephemeral port.</param>
    /// <returns>The configuration.</returns>
    /// <exception cref="ConfigurationException">A value is missing or malformed.</exception>
    public static AppConfiguration Parse(
        string? apiBaseUrl,
        string? discordApplicationId,
        bool allowsLocalHttp,
        string? redirectPort = null)
    {
        var urlText = apiBaseUrl?.Trim() ?? "";
        if (urlText.Length == 0)
        {
            throw new ConfigurationException(ConfigurationFailure.MissingApiBaseUrl);
        }

        var url = NormalizeBaseUrl(urlText, allowsLocalHttp);
        var rawId = discordApplicationId?.Trim() ?? "";
        if (rawId.Length == 0)
        {
            throw new ConfigurationException(ConfigurationFailure.MissingApplicationId);
        }

        string identifier;
        try
        {
            identifier = Ffi.BotgeClientUniffiMethods.ValidateSnowflake(rawId, "Discord application ID");
        }
        catch (Ffi.BotgeCoreException)
        {
            throw new ConfigurationException(ConfigurationFailure.InvalidApplicationId);
        }

        int? port = null;
        var portText = redirectPort?.Trim() ?? "";
        if (portText.Length > 0)
        {
            if (!int.TryParse(portText, NumberStyles.None, CultureInfo.InvariantCulture, out var parsed)
                || parsed is < 1 or > 65535)
            {
                throw new ConfigurationException(ConfigurationFailure.InvalidRedirectPort);
            }

            port = parsed;
        }

        return new AppConfiguration(url, identifier, port);
    }

    /// <summary>Whether <paramref name="text"/> is a Discord snowflake: 17 to 20 digits.</summary>
    /// <param name="text">The candidate ID.</param>
    /// <returns><see langword="true"/> when it is a snowflake.</returns>
    public static bool IsSnowflake(string text)
    {
        if (text.Length is < 17 or > 20 || text.Length != text.Trim().Length)
        {
            return false;
        }

        try
        {
            _ = Ffi.BotgeClientUniffiMethods.ValidateSnowflake(text, "ID");
            return true;
        }
        catch (Ffi.BotgeCoreException)
        {
            return false;
        }
    }

    private static Uri NormalizeBaseUrl(string urlText, bool allowsLocalHttp)
    {
        try
        {
            var normalized = Ffi.BotgeClientUniffiMethods.NormalizeApiBaseUrl(urlText, Ffi.ServerUrlPolicy.Strict);
            var url = new Uri(normalized.BaseUrl + "/");
            return !allowsLocalHttp && url.Scheme != Uri.UriSchemeHttps
                ? throw new ConfigurationException(ConfigurationFailure.InvalidApiBaseUrl)
                : url;
        }
        catch (Ffi.BotgeCoreException)
        {
            return !allowsLocalHttp
                || !Uri.TryCreate(urlText, UriKind.Absolute, out var candidate)
                || !IsLocalHttpUrl(candidate)
                ? throw new ConfigurationException(ConfigurationFailure.InvalidApiBaseUrl)
                : candidate.AbsoluteUri.EndsWith('/', StringComparison.Ordinal)
                ? candidate
                : new Uri(candidate.AbsoluteUri + "/");
        }
    }

    private static bool IsLocalHttpUrl(Uri url) =>
        url.Scheme == Uri.UriSchemeHttp
        && string.IsNullOrEmpty(url.UserInfo)
        && url.Query.Length == 0
        && url.Fragment.Length == 0
        && !string.IsNullOrEmpty(url.Host)
        && IsLocalHost(url.Host);

    private static bool IsLocalHost(string host)
    {
        if (host.EndsWith(".local", StringComparison.Ordinal))
        {
            return true;
        }

        var addressText = host.Length >= 2 && host[0] == '[' && host[^1] == ']'
            ? host[1..^1]
            : host;
        return IPAddress.TryParse(addressText, out var ip) && LocalNetworks.Any(network => network.Contains(ip));
    }
}
