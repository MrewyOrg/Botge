using System.Net.Http.Headers;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Api;

/// <summary>Calls the Botge app API with the signed-in user's Discord token.</summary>
/// <param name="baseUrl">The app API base URL.</param>
/// <param name="session">Provides and renews the bearer token.</param>
/// <param name="http">Sends requests.</param>
public sealed class BotgeApi(Uri baseUrl, AuthSession session, HttpClient http)
{
    /// <summary>Most emotes one batch request may change.</summary>
    public const int MaxBatch = 12;

    /// <summary>The app API base URL.</summary>
    public Uri BaseUrl { get; } = baseUrl.AbsoluteUri.EndsWith('/', StringComparison.Ordinal)
        ? baseUrl
        : new Uri(baseUrl.AbsoluteUri + "/");

    /// <summary>Lists the servers the user shares with Botge.</summary>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The shared servers.</returns>
    public async Task<IReadOnlyList<SharedGuild>> GuildsAsync(CancellationToken cancellationToken = default)
    {
        var text = await PostRawAsync("guilds", "{}", cancellationToken).ConfigureAwait(false);
        return Decode(() =>
        {
            var response = Ffi.BotgeClientUniffiMethods.ParseGuildsResponse(text);
            return (IReadOnlyList<SharedGuild>)[.. response.Guilds.Select(CoreBridge.FromFfi)];
        });
    }

    /// <summary>Loads a server's emote catalog.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The catalog.</returns>
    public async Task<Catalog> CatalogAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("catalog", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseCatalogPage(WithDefaultField(text, "message", string.Empty))));
    }

    /// <summary>Adds one 7TV emote.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="emoteId">The 7TV emote ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The server's confirmation.</returns>
    public async Task<string> AddEmoteAsync(
        string guildId,
        string emoteId,
        CancellationToken cancellationToken = default)
    {
        var body = Encode(() =>
            Ffi.BotgeClientUniffiMethods.EncodeChangeEmoteRequest(new Ffi.ChangeEmoteRequest(guildId, emoteId)));
        var text = await PostRawAsync("emotes", body, cancellationToken).ConfigureAwait(false);
        return Decode(() =>
            Ffi.BotgeClientUniffiMethods.ParseAddEmoteResponse(WithDefaultField(text, "added", true)).Message);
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
        var body = Encode(() =>
            Ffi.BotgeClientUniffiMethods.EncodeChangeEmoteRequest(new Ffi.ChangeEmoteRequest(guildId, emoteId)));
        var text = await PostRawAsync("emotes/remove", body, cancellationToken).ConfigureAwait(false);
        return Decode(() =>
            Ffi.BotgeClientUniffiMethods.ParseRemoveEmoteResponse(WithDefaultField(text, "removed", true)).Message);
    }

    /// <summary>Applies one action to up to <see cref="MaxBatch"/> distinct emotes.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="action">Add or remove.</param>
    /// <param name="emoteIds">Distinct 7TV emote IDs.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>One result per ID, in request order.</returns>
    public async Task<IReadOnlyList<EmoteChange>> ChangeEmotesAsync(
        string guildId,
        EmoteAction action,
        IReadOnlyList<string> emoteIds,
        CancellationToken cancellationToken = default)
    {
        if (emoteIds.Count is < 1 or > MaxBatch || emoteIds.Distinct(StringComparer.Ordinal).Count() != emoteIds.Count)
        {
            throw new ApiException(ApiFailure.Rejected, $"Choose between 1 and {MaxBatch} different emotes.");
        }

        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeChangeEmotesRequest(
            new Ffi.ChangeEmotesRequest(guildId, CoreBridge.ToFfi(action), [.. emoteIds])));
        var text = await PostRawAsync("emotes/batch", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => (IReadOnlyList<EmoteChange>)[
            .. Ffi.BotgeClientUniffiMethods.ParseEmoteChangesStrict(text).Select(CoreBridge.FromFfi),
        ]);
    }

    /// <summary>Loads voice settings and the channels Botge can join.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved settings and channels.</returns>
    public async Task<VoiceOptions> VoiceOptionsAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("settings", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseVoiceSettingsResponse(text)));
    }

    /// <summary>Saves voice settings.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="settings">The new settings.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved settings and channels.</returns>
    public async Task<VoiceOptions> SaveVoiceAsync(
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

        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeSaveVoiceSettingsRequest(
            new Ffi.SaveVoiceSettingsRequest(guildId, CoreBridge.ToFfi(normalized))));
        var text = await PostRawAsync("settings/voice", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseVoiceSettingsResponse(text)));
    }

    /// <summary>Loads the emote policy and the server's roles.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The policy and roles.</returns>
    public async Task<EmotePolicyOptions> EmotePolicyAsync(
        string guildId,
        CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("settings/emotes/read", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseEmoteSettingsResponse(text)));
    }

    /// <summary>Saves the emote policy.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="policy">The new policy.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The saved policy and roles.</returns>
    public async Task<EmotePolicyOptions> SaveEmotePolicyAsync(
        string guildId,
        EmotePolicy policy,
        CancellationToken cancellationToken = default)
    {
        var normalized = policy.Normalized();
        if (!normalized.IsValid)
        {
            throw new ApiException(ApiFailure.Rejected, "Check the emote sources and roles.");
        }

        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeSaveEmoteSettingsRequest(
            new Ffi.SaveEmoteSettingsRequest(
                guildId,
                new Ffi.GuildEmotesPayload(
                    normalized.SevenTvSet,
                    normalized.AllowsEveryone,
                    [.. normalized.AllowedRoleIds]))));
        var text = await PostRawAsync("settings/emotes", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseEmoteSettingsResponse(text)));
    }

    /// <summary>Lists retained catalog revisions.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The current revision and its history.</returns>
    public async Task<CatalogHistory> CatalogHistoryAsync(
        string guildId,
        CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("catalog/history", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseCatalogHistoryResponse(text)));
    }

    /// <summary>Previews restoring one revision.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="revision">The revision to preview.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The changes a restore would make.</returns>
    public async Task<CatalogPreview> PreviewCatalogRestoreAsync(
        string guildId,
        ulong revision,
        CancellationToken cancellationToken = default)
    {
        var body = Encode(() =>
            Ffi.BotgeClientUniffiMethods.EncodePreviewRevisionRequest(new Ffi.PreviewRevisionRequest(guildId, revision)));
        var text = await PostRawAsync("catalog/history/preview", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseCatalogPreview(text)));
    }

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
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeConfirmRestoreRequest(
            new Ffi.ConfirmRestoreRequest(guildId, preview.TargetRevision, preview.CurrentRevision)));
        var text = await PostRawAsync("catalog/history/restore", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => Ffi.BotgeClientUniffiMethods.ParseRestoredCatalogResponse(text).CurrentRevision);
    }

    /// <summary>Loads the signed-in user's border color.</summary>
    /// <param name="guildId">Any server the user shares with Botge.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The color, or <see langword="null"/> when there is none.</returns>
    public async Task<BorderColor?> BorderColorAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("settings/border/read", body, cancellationToken).ConfigureAwait(false);
        var response = Decode(() => Ffi.BotgeClientUniffiMethods.ParseBorderResponse(text));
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
        var body = Encode(() =>
            Ffi.BotgeClientUniffiMethods.EncodeSaveBorderRequest(new Ffi.SaveBorderRequest(guildId, color?.Hex ?? "")));
        var text = await PostRawAsync("settings/border", body, cancellationToken).ConfigureAwait(false);
        var response = Decode(() => Ffi.BotgeClientUniffiMethods.ParseBorderResponse(text));
        return ParseBorder(response.Color);
    }

    /// <summary>Issues a one-use catalog watch ticket.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The ticket.</returns>
    public async Task<string> WatchTicketAsync(string guildId, CancellationToken cancellationToken = default)
    {
        var body = Encode(() => Ffi.BotgeClientUniffiMethods.EncodeGuildRequest(new Ffi.GuildRequest(guildId)));
        var text = await PostRawAsync("catalog/watch", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => Ffi.BotgeClientUniffiMethods.ParseWatchTicket(text).Ticket);
    }

    /// <summary>Issues a one-use Guess room ticket.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="instanceId">The room instance ID.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The ticket and the user's Discord account ID.</returns>
    public async Task<GameTicket> GameTicketAsync(
        string guildId,
        string instanceId,
        CancellationToken cancellationToken = default)
    {
        var body = Encode(() =>
            Ffi.BotgeClientUniffiMethods.EncodeJoinGameRequest(new Ffi.JoinGameRequest(guildId, instanceId)));
        var text = await PostRawAsync("game/join", body, cancellationToken).ConfigureAwait(false);
        return Decode(() => CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseGameTicket(text)));
    }

    /// <summary>The WebSocket URL for a route under the API base.</summary>
    /// <param name="path">The route, such as <c>game/ws</c>.</param>
    /// <returns>The ws or wss URL.</returns>
    public Uri SocketUrl(string path) =>
        new(Ffi.BotgeClientUniffiMethods.SocketWsUrl(BaseUrl.AbsoluteUri, path));

    /// <summary>The round image URL, or <see langword="null"/> when the token is not a safe path segment.</summary>
    /// <param name="token">The image token from a game state.</param>
    /// <returns>The image URL.</returns>
    public Uri? ImageUrl(string token) =>
        Ffi.BotgeClientUniffiMethods.IsValidGameImageToken(token)
            ? new Uri(BaseUrl, "game/image/" + token)
            : null;

    /// <summary>
    /// Downloads a Guess round image with the bearer token, renewing it once when Botge reports it expired.
    /// Botge serves round images only this way, to players seated in the room.
    /// </summary>
    /// <param name="url">The URL from <see cref="ImageUrl"/>, below the API's <c>game/image/</c>.</param>
    /// <param name="cancellationToken">Cancels the download.</param>
    /// <returns>The image bytes.</returns>
    /// <exception cref="ApiException">
    /// The URL is outside the API's round images, so nothing was sent, or the image was refused or could not be downloaded.
    /// </exception>
    public Task<byte[]> RoundImageAsync(Uri url, CancellationToken cancellationToken = default) =>
        !IsRoundImage(url)
            ? Task.FromException<byte[]>(new ApiException(ApiFailure.Rejected, "Round images load only from Botge."))
            : SendAsync(
                token =>
                {
                    var request = new HttpRequestMessage(HttpMethod.Get, url);
                    request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", token);
                    return request;
                },
                BoundedHttp.ImageMaxBytes,
                failedToken: null,
                cancellationToken);

    private bool IsRoundImage(Uri url)
    {
        var images = new Uri(BaseUrl, "game/image/");
        return url.IsAbsoluteUri && images.IsBaseOf(url) && url.AbsoluteUri.Length > images.AbsoluteUri.Length;
    }

    private async Task<string> PostRawAsync(string path, string jsonBody, CancellationToken cancellationToken)
    {
        var data = await SendAsync(
            token => JsonRequest(path, jsonBody, token),
            BoundedHttp.DefaultMaxBytes,
            failedToken: null,
            cancellationToken).ConfigureAwait(false);
        return Encoding.UTF8.GetString(data);
    }

    private HttpRequestMessage JsonRequest(string path, string jsonBody, string token)
    {
        var request = new HttpRequestMessage(HttpMethod.Post, new Uri(BaseUrl, path))
        {
            Content = new StringContent(jsonBody, Encoding.UTF8, "application/json"),
        };
        request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", token);
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));
        return request;
    }

    private async Task<byte[]> SendAsync(
        Func<string, HttpRequestMessage> makeRequest,
        int maxBytes,
        string? failedToken,
        CancellationToken cancellationToken)
    {
        string token;
        try
        {
            token = failedToken is not null
                ? (await session.RenewAsync(failedToken, cancellationToken).ConfigureAwait(false)).AccessToken
                : await session.AccessTokenAsync(cancellationToken).ConfigureAwait(false);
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

        using var request = makeRequest(token);

        try
        {
            using var response = await http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
                .ConfigureAwait(false);
            var payload = await BoundedHttp.ReadBytesAsync(response.Content, maxBytes, cancellationToken)
                .ConfigureAwait(false);
            if (response.IsSuccessStatusCode)
            {
                return payload;
            }

            var mapped = Ffi.BotgeClientUniffiMethods.MapHttpError((ushort)response.StatusCode, payload);
            if ((int)response.StatusCode == 401)
            {
                return !HasOAuthExpiredCode(payload) || failedToken is not null
                    ? throw new ApiException(ApiFailure.SignedOut)
                    : await SendAsync(makeRequest, maxBytes, token, cancellationToken).ConfigureAwait(false);
            }

            var failure = (int)response.StatusCode == 503 ? ApiFailure.Busy : CoreBridge.ToApiFailure(mapped.Kind);
            var detail = mapped.Message.StartsWith("Botge returned HTTP ", StringComparison.Ordinal)
                ? null
                : mapped.Message;
            throw new ApiException(failure, detail);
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

    private static T Decode<T>(Func<T> parse)
    {
        try
        {
            return parse();
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToApiException(exception);
        }
    }

    private static string Encode(Func<string> serialize)
    {
        try
        {
            return serialize();
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToApiException(exception);
        }
    }

    private static string WithDefaultField(string json, string propertyName, JsonNode defaultValue)
    {
        try
        {
            if (JsonNode.Parse(json) is JsonObject obj && !obj.ContainsKey(propertyName))
            {
                obj[propertyName] = defaultValue;
                return obj.ToJsonString();
            }
        }
        catch (JsonException)
        {
            // Let Rust's parser report malformed payloads consistently.
        }

        return json;
    }

    private static bool HasOAuthExpiredCode(byte[] payload)
    {
        try
        {
            using var document = JsonDocument.Parse(payload);
            return document.RootElement.ValueKind == JsonValueKind.Object
                && document.RootElement.TryGetProperty("code", out var code)
                && code.ValueKind == JsonValueKind.String
                && code.GetString() == "oauth_expired";
        }
        catch (JsonException)
        {
            return false;
        }
    }

    private static BorderColor? ParseBorder(string color) =>
        color.Length == 0
            ? null
            : BorderColor.Parse(color) ?? throw new ApiException(ApiFailure.Malformed);
}
