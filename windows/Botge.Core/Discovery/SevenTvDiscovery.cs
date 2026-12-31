using System.Net.Http.Headers;
using System.Text;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Discovery;

/// <summary>A page of public 7TV emotes.</summary>
/// <param name="Emotes">Accepted emotes, without server state.</param>
/// <param name="PageCount">The number of pages 7TV reports.</param>
public sealed record DiscoveryPage(IReadOnlyList<CatalogEmote> Emotes, int PageCount);

/// <summary>A public 7TV ranking.</summary>
public enum DiscoveryMode
{
    /// <summary>This week's trending emotes.</summary>
    Trending,

    /// <summary>All-time most used emotes.</summary>
    Top,
}

/// <summary>Fetches public 7TV discovery pages and drops unsafe entries.</summary>
/// <param name="http">Sends requests to 7TV.</param>
public sealed class SevenTvDiscovery(HttpClient http)
{
    /// <summary>Results per page.</summary>
    public const int PageSize = 24;

    /// <summary>The 7TV GraphQL endpoint.</summary>
    public static readonly Uri Endpoint = new("https://7tv.io/v4/gql");

    /// <summary>Fetches one page of a ranking.</summary>
    /// <param name="mode">The ranking.</param>
    /// <param name="page">The one-based page number.</param>
    /// <param name="filter">Search text, motion, overlay and tags.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>The accepted emotes and the page count.</returns>
    public async Task<DiscoveryPage> PageAsync(
        DiscoveryMode mode,
        int page,
        EmoteFilter filter,
        CancellationToken cancellationToken = default)
    {
        using var request = new HttpRequestMessage(HttpMethod.Post, Endpoint)
        {
            Content = new StringContent(RequestBody(mode, page, filter), Encoding.UTF8, "application/json"),
        };
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));
        try
        {
            using var response = await http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
                .ConfigureAwait(false);
            if (!response.IsSuccessStatusCode)
            {
                throw new ApiException(ApiFailure.Unavailable, "7TV is unavailable. Try again shortly.");
            }

            var body = await BoundedHttp.ReadStringAsync(response.Content, BoundedHttp.DefaultMaxBytes, cancellationToken)
                .ConfigureAwait(false);
            return Parse(body);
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

    /// <summary>Builds the GraphQL body for one page.</summary>
    /// <param name="mode">The ranking.</param>
    /// <param name="page">The one-based page number.</param>
    /// <param name="filter">The search and filter settings.</param>
    /// <returns>The JSON body.</returns>
    public static string RequestBody(DiscoveryMode mode, int page, EmoteFilter filter) =>
        Ffi.BotgeClientUniffiMethods.BuildDiscoveryRequest(
            CoreBridge.ToFfi(mode),
            (uint)Math.Max(1, page),
            CoreBridge.ToFfi(filter));

    /// <summary>Decodes a GraphQL page and drops unsafe items.</summary>
    /// <param name="json">The response body.</param>
    /// <returns>The accepted page.</returns>
    public static DiscoveryPage Parse(string json)
    {
        try
        {
            return CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.ParseSeventvPage(json, Ffi.CdnOrigin.RelativeProxy));
        }
        catch (Ffi.BotgeCoreException exception)
        {
            throw CoreBridge.ToApiException(exception);
        }
    }
}
