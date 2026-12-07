using System.Buffers;
using System.Net.Http.Headers;
using System.Net.Http.Json;
using System.Text.Json;

namespace Botge.Api;

/// <summary>Calls the Botge app API with the signed-in user's Discord token.</summary>
public sealed class BotgeApi
{
    /// <summary>Most emotes one batch request may change.</summary>
    public const int MaxBatch = 12;

    private const string ExpiredCode = "oauth_expired";

    private static readonly SearchValues<char> TokenChars =
        SearchValues.Create("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_");

    private readonly AuthSession _session;
    private readonly HttpClient _http;

    /// <summary>Creates a client for one deployment.</summary>
    /// <param name="baseUrl">The app API base URL.</param>
    /// <param name="session">Provides and renews the bearer token.</param>
    /// <param name="http">Sends requests.</param>
    public BotgeApi(Uri baseUrl, AuthSession session, HttpClient http)
    {
        BaseUrl = baseUrl.AbsoluteUri.EndsWith('/', StringComparison.Ordinal) ? baseUrl : new Uri(baseUrl.AbsoluteUri + "/");
        _session = session;
        _http = http;
    }

    /// <summary>The app API base URL.</summary>
    public Uri BaseUrl { get; }

    /// <summary>Lists the servers the user shares with Botge.</summary>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The shared servers.</returns>
    public async Task<IReadOnlyList<SharedGuild>> GuildsAsync(CancellationToken cancellationToken = default)
    {
        var list = await PostAsync<GuildList>("guilds", new { }, cancellationToken).ConfigureAwait(false);
        return list.Guilds;
    }

    /// <summary>Loads a server's emote catalog.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The catalog.</returns>
    public Task<Catalog> CatalogAsync(string guildId, CancellationToken cancellationToken = default) =>
        PostAsync<Catalog>("catalog", new GuildBody(guildId), cancellationToken);

    /// <summary>Adds one 7TV emote.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="emoteId">The 7TV emote ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The server's confirmation.</returns>
    public async Task<string> AddEmoteAsync(string guildId, string emoteId, CancellationToken cancellationToken = default)
    {
        var response = await PostAsync<MessageBody>("emotes", new EmoteBody(guildId, emoteId), cancellationToken)
            .ConfigureAwait(false);
        return response.Message;
    }

    /// <summary>Removes one individually added 7TV emote.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="emoteId">The 7TV emote ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The server's confirmation.</returns>
    public async Task<string> RemoveEmoteAsync(
        string guildId,
        string emoteId,
        CancellationToken cancellationToken = default)
    {
        var response = await PostAsync<MessageBody>(
            "emotes/remove",
            new EmoteBody(guildId, emoteId),
            cancellationToken).ConfigureAwait(false);
        return response.Message;
    }

    /// <summary>Applies one action to up to <see cref="MaxBatch"/> distinct emotes.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="action">Add or remove.</param>
    /// <param name="emoteIds">Distinct 7TV emote IDs.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>One result per ID, in request order.</returns>
    public Task<IReadOnlyList<EmoteChange>> ChangeEmotesAsync(
        string guildId,
        EmoteAction action,
        IReadOnlyList<string> emoteIds,
        CancellationToken cancellationToken = default)
    {
        if (emoteIds.Count is < 1 or > MaxBatch || emoteIds.Distinct(StringComparer.Ordinal).Count() != emoteIds.Count)
        {
            throw new ApiException(ApiFailure.Rejected, $"Choose between 1 and {MaxBatch} different emotes.");
        }

        return PostAsync<IReadOnlyList<EmoteChange>>(
            "emotes/batch",
            new BatchBody(guildId, action, emoteIds),
            cancellationToken);
    }

    /// <summary>Loads voice settings and the channels Botge can join.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved settings and channels.</returns>
    public Task<VoiceOptions> VoiceOptionsAsync(string guildId, CancellationToken cancellationToken = default) =>
        PostAsync<VoiceOptions>("settings", new GuildBody(guildId), cancellationToken);

    /// <summary>Saves voice settings.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="settings">The new settings.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved settings and channels.</returns>
    public Task<VoiceOptions> SaveVoiceAsync(
        string guildId,
        VoiceSettings settings,
        CancellationToken cancellationToken = default)
    {
        var normalized = settings.Normalized();
        if (!normalized.IsStatusValid)
        {
            throw new ApiException(
                ApiFailure.Rejected,
                "The status can't contain control characters or exceed 128 bytes.");
        }

        return PostAsync<VoiceOptions>("settings/voice", new VoiceBody(guildId, normalized), cancellationToken);
    }

    /// <summary>Loads the emote policy and the server's roles.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The policy and roles.</returns>
    public Task<EmotePolicyOptions> EmotePolicyAsync(string guildId, CancellationToken cancellationToken = default) =>
        PostAsync<EmotePolicyOptions>("settings/emotes/read", new GuildBody(guildId), cancellationToken);

    /// <summary>Saves the emote policy.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="policy">The new policy.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved policy and roles.</returns>
    public Task<EmotePolicyOptions> SaveEmotePolicyAsync(
        string guildId,
        EmotePolicy policy,
        CancellationToken cancellationToken = default)
    {
        var normalized = policy.Normalized();
        if (!normalized.IsValid)
        {
            throw new ApiException(ApiFailure.Rejected, "Check the emote sources and roles.");
        }

        return PostAsync<EmotePolicyOptions>("settings/emotes", new EmotePolicyBody(guildId, normalized), cancellationToken);
    }

    /// <summary>Lists retained catalog revisions.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The current revision and its history.</returns>
    public Task<CatalogHistory> CatalogHistoryAsync(string guildId, CancellationToken cancellationToken = default) =>
        PostAsync<CatalogHistory>("catalog/history", new GuildBody(guildId), cancellationToken);

    /// <summary>Previews restoring one revision.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="revision">The revision to preview.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The changes a restore would make.</returns>
    public Task<CatalogPreview> PreviewCatalogRestoreAsync(
        string guildId,
        ulong revision,
        CancellationToken cancellationToken = default) =>
        PostAsync<CatalogPreview>("catalog/history/preview", new RevisionBody(guildId, revision), cancellationToken);

    /// <summary>Confirms a preview and returns the new current revision.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="preview">The preview the user confirmed.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The revision number after the restore.</returns>
    public async Task<ulong> RestoreCatalogAsync(
        string guildId,
        CatalogPreview preview,
        CancellationToken cancellationToken = default)
    {
        var restored = await PostAsync<RestoredRevision>(
            "catalog/history/restore",
            new ConfirmRestoreBody(guildId, preview.TargetRevision, preview.CurrentRevision),
            cancellationToken).ConfigureAwait(false);
        return restored.CurrentRevision;
    }

    /// <summary>Loads the signed-in user's border color.</summary>
    /// <param name="guildId">Any server the user shares with Botge.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The color, or <see langword="null"/> when there is none.</returns>
    public async Task<BorderColor?> BorderColorAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var response = await PostAsync<BorderBody>("settings/border/read", new GuildBody(guildId), cancellationToken)
            .ConfigureAwait(false);
        return ParseBorder(response.Color);
    }

    /// <summary>Saves or clears the signed-in user's border color.</summary>
    /// <param name="guildId">Any server the user shares with Botge.</param>
    /// <param name="color">The new color, or <see langword="null"/> to clear it.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved color.</returns>
    public async Task<BorderColor?> SaveBorderAsync(
        string guildId,
        BorderColor? color,
        CancellationToken cancellationToken = default)
    {
        var response = await PostAsync<BorderBody>(
            "settings/border",
            new BorderSaveBody(guildId, color?.Hex ?? ""),
            cancellationToken).ConfigureAwait(false);
        return ParseBorder(response.Color);
    }

    /// <summary>Issues a one-use catalog watch ticket.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The ticket.</returns>
    public async Task<string> WatchTicketAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var response = await PostAsync<TicketBody>("catalog/watch", new GuildBody(guildId), cancellationToken)
            .ConfigureAwait(false);
        return response.Ticket;
    }

    /// <summary>Issues a one-use Guess room ticket.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="instanceId">The room instance ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The ticket and the user's Discord account ID.</returns>
    public Task<GameTicket> GameTicketAsync(
        string guildId,
        string instanceId,
        CancellationToken cancellationToken = default) =>
        PostAsync<GameTicket>("game/join", new JoinBody(guildId, instanceId), cancellationToken);

    /// <summary>The WebSocket URL for a route under the API base.</summary>
    /// <param name="path">The route, such as <c>game/ws</c>.</param>
    /// <returns>The ws or wss URL.</returns>
    public Uri SocketUrl(string path)
    {
        var http = new Uri(BaseUrl, path);
        var builder = new UriBuilder(http) { Scheme = http.Scheme == Uri.UriSchemeHttps ? "wss" : "ws" };
        return builder.Uri;
    }

    /// <summary>The round image URL, or <see langword="null"/> when the token is not a safe path segment.</summary>
    /// <param name="token">The image token from a game state.</param>
    /// <returns>The image URL.</returns>
    public Uri? ImageUrl(string token)
    {
        if (token.Length == 0 || token.AsSpan().ContainsAnyExcept(TokenChars))
        {
            return null;
        }

        return new Uri(BaseUrl, "game/image/" + token);
    }

    private async Task<T> PostAsync<T>(string path, object body, CancellationToken cancellationToken)
    {
        var data = await SendAsync(path, body, failedToken: null, cancellationToken).ConfigureAwait(false);
        try
        {
            return JsonSerializer.Deserialize<T>(data, BotgeJson.Options)
                ?? throw new ApiException(ApiFailure.Malformed);
        }
        catch (JsonException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
    }

    private async Task<byte[]> SendAsync(
        string path,
        object body,
        string? failedToken,
        CancellationToken cancellationToken)
    {
        string token;
        try
        {
            token = failedToken is not null
                ? (await _session.RenewAsync(failedToken, cancellationToken).ConfigureAwait(false)).AccessToken
                : await _session.AccessTokenAsync(cancellationToken).ConfigureAwait(false);
        }
        catch (SignedOutException)
        {
            throw new ApiException(ApiFailure.SignedOut);
        }
        catch (InvalidDataException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
        catch (HttpRequestException)
        {
            throw new ApiException(ApiFailure.Network);
        }
        catch (LoginException)
        {
            throw new ApiException(ApiFailure.Network);
        }

        using var request = new HttpRequestMessage(HttpMethod.Post, new Uri(BaseUrl, path))
        {
            Content = JsonContent.Create(body, options: BotgeJson.Options),
        };
        request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", token);
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));

        try
        {
            using var response = await _http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
                .ConfigureAwait(false);
            var payload = await BoundedHttp.ReadBytesAsync(response.Content, BoundedHttp.DefaultMaxBytes, cancellationToken)
                .ConfigureAwait(false);
            if (response.IsSuccessStatusCode)
            {
                return payload;
            }

            var failure = TryError(payload);
            if ((int)response.StatusCode == 401)
            {
                if (failure?.Code != ExpiredCode || failedToken is not null)
                {
                    throw new ApiException(ApiFailure.SignedOut);
                }

                return await SendAsync(path, body, token, cancellationToken).ConfigureAwait(false);
            }

            var detail = string.IsNullOrEmpty(failure?.Message) ? null : failure.Message;
            throw new ApiException((int)response.StatusCode, detail);
        }
        catch (InvalidDataException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
        catch (HttpRequestException)
        {
            throw new ApiException(ApiFailure.Network);
        }
        catch (IOException)
        {
            throw new ApiException(ApiFailure.Network);
        }
        catch (OperationCanceledException) when (!cancellationToken.IsCancellationRequested)
        {
            throw new ApiException(ApiFailure.Network);
        }
    }

    private static BorderColor? ParseBorder(string color)
    {
        if (color.Length == 0)
        {
            return null;
        }

        return BorderColor.Parse(color) ?? throw new ApiException(ApiFailure.Malformed);
    }

    private static ErrorBody? TryError(byte[] payload)
    {
        try
        {
            return JsonSerializer.Deserialize<ErrorBody>(payload, BotgeJson.Options);
        }
        catch (JsonException)
        {
            return null;
        }
    }
}
