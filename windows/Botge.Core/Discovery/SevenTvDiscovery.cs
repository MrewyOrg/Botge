using System.Net.Http.Headers;
using System.Net.Http.Json;
using System.Text.Json;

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
public sealed class SevenTvDiscovery
{
    /// <summary>Results per page.</summary>
    public const int PageSize = 24;

    /// <summary>The 7TV GraphQL endpoint.</summary>
    public static readonly Uri Endpoint = new("https://7tv.io/v4/gql");

    private const string QueryText =
        "query Discover($query: String, $page: Int!, $perPage: Int!, $sort: Sort!, $filters: Filters, $tags: Tags) "
        + "{ emotes { search(query: $query, page: $page, perPage: $perPage, sort: $sort, filters: $filters, tags: $tags) "
        + "{ pageCount items { id defaultName tags flags { animated nsfw private publicListed defaultZeroWidth } images { url } } } } }";

    private readonly HttpClient _http;

    /// <summary>Creates a client.</summary>
    /// <param name="http">Sends requests to 7TV.</param>
    public SevenTvDiscovery(HttpClient http) => _http = http;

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
            Content = JsonContent.Create(BuildRequest(mode, page, filter), options: BotgeJson.Options),
        };
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));
        try
        {
            using var response = await _http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, cancellationToken)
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
        JsonSerializer.Serialize(BuildRequest(mode, page, filter), BotgeJson.Options);

    private static GraphQlRequest BuildRequest(DiscoveryMode mode, int page, EmoteFilter filter)
    {
        var filters = new GraphQlFilters(
            Nsfw: false,
            Animated: filter.Motion == MotionFilter.Any ? null : filter.Motion == MotionFilter.Animated,
            DefaultZeroWidth: filter.Overlay == OverlayFilter.Any ? null : filter.Overlay == OverlayFilter.Overlaying);
        var sort = new GraphQlSort(mode == DiscoveryMode.Top ? "TOP_ALL_TIME" : "TRENDING_WEEKLY", "DESCENDING");
        var tags = filter.TagTerms.Count > 0 ? new GraphQlTags("ALL", filter.TagTerms) : null;
        return new GraphQlRequest(
            QueryText,
            new GraphQlVariables(filter.Query.Trim(), page, PageSize, sort, filters, tags));
    }

    /// <summary>Decodes a GraphQL page and drops unsafe items.</summary>
    /// <param name="json">The response body.</param>
    /// <returns>The accepted page.</returns>
    public static DiscoveryPage Parse(string json)
    {
        try
        {
            using var document = JsonDocument.Parse(json);
            var root = document.RootElement;
            if (root.ValueKind != JsonValueKind.Object || root.TryGetProperty("errors", out _))
            {
                throw new ApiException(ApiFailure.Malformed);
            }

            var search = root.GetProperty("data").GetProperty("emotes").GetProperty("search");
            var pageCount = search.GetProperty("pageCount").GetInt32();
            if (pageCount < 0)
            {
                throw new ApiException(ApiFailure.Malformed);
            }

            var emotes = search.GetProperty("items")
                .EnumerateArray()
                .Select(ParseEmote)
                .OfType<CatalogEmote>()
                .ToList();

            return new DiscoveryPage(emotes, pageCount);
        }
        catch (ApiException)
        {
            throw;
        }
        catch (JsonException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
        catch (KeyNotFoundException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
        catch (InvalidOperationException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
        catch (FormatException)
        {
            throw new ApiException(ApiFailure.Malformed);
        }
    }

    private static CatalogEmote? ParseEmote(JsonElement item)
    {
        if (item.ValueKind != JsonValueKind.Object)
        {
            return null;
        }

        if (!item.TryGetProperty("id", out var idElement)
            || idElement.ValueKind != JsonValueKind.String
            || idElement.GetString() is not { } id
            || !SevenTvId.IsValid(id))
        {
            return null;
        }

        if (!item.TryGetProperty("defaultName", out var nameElement)
            || nameElement.ValueKind != JsonValueKind.String
            || nameElement.GetString() is not { } name
            || !Acceptable(name))
        {
            return null;
        }

        if (!item.TryGetProperty("flags", out var flags) || flags.ValueKind != JsonValueKind.Object)
        {
            return null;
        }

        if (TryFlag(flags, "nsfw") is not false
            || TryFlag(flags, "private") is not false
            || TryFlag(flags, "publicListed") is not true
            || TryFlag(flags, "animated") is not { } isAnimated)
        {
            return null;
        }

        var isOverlay = TryFlag(flags, "defaultZeroWidth") is true;
        var urls = item.TryGetProperty("images", out var images) && images.ValueKind == JsonValueKind.Array
            ? images.EnumerateArray()
                .Select(static image => image.ValueKind == JsonValueKind.Object
                    && image.TryGetProperty("url", out var url)
                    && url.ValueKind == JsonValueKind.String
                    ? url.GetString()
                    : null)
                .OfType<string>()
                .ToHashSet(StringComparer.Ordinal)
            : [with(StringComparer.Ordinal)];

        var tile = ImagePath(urls, id, ["2x", "1x", "3x", "4x"]);
        if (tile is null)
        {
            return null;
        }

        var preview = ImagePath(urls, id, ["4x", "3x", "2x", "1x"]);
        return new CatalogEmote
        {
            Name = name,
            Source = EmoteSource.SevenTv,
            Image = tile,
            IsAnimated = isAnimated,
            IsOverlay = isOverlay,
            Tags = ReadTags(item),
            SevenTvId = id,
            Preview = preview == tile ? null : preview,
        };
    }

    private static bool? TryFlag(JsonElement flags, string name)
    {
        if (!flags.TryGetProperty(name, out var value))
        {
            return null;
        }

        return value.ValueKind switch
        {
            JsonValueKind.True => true,
            JsonValueKind.False => false,
            _ => null,
        };
    }

    private static List<string> ReadTags(JsonElement item)
    {
        List<string> tags = [];
        if (!item.TryGetProperty("tags", out var tagElement) || tagElement.ValueKind != JsonValueKind.Array)
        {
            return tags;
        }

        foreach (var tag in tagElement.EnumerateArray())
        {
            if (tag.ValueKind != JsonValueKind.String || tag.GetString() is not { } value)
            {
                continue;
            }

            var trimmed = value.Trim();
            if (trimmed.Length > 0 && !tags.Contains(trimmed, StringComparer.Ordinal) && tags.Count < 32)
            {
                tags.Add(trimmed);
            }
        }

        return tags;
    }

    private static bool Acceptable(string name) =>
        name.Trim().Length > 0
        && name.EnumerateRunes().Count() <= 80
        && name.All(static character => !char.IsControl(character));

    private static readonly string[] Formats = ["webp", "avif", "png", "gif"];

    private static string? ImagePath(HashSet<string> urls, string id, IReadOnlyList<string> sizes)
    {
        foreach (var path in sizes.SelectMany(size =>
            Formats.Select(format => $"/emote/{id}/{size}.{format}")))
        {
            if (urls.Contains("https://cdn.7tv.app" + path))
            {
                return "/7tv-cdn" + path;
            }
        }

        return null;
    }

    private sealed record GraphQlRequest(string Query, GraphQlVariables Variables);

    private sealed record GraphQlVariables(
        string Query,
        int Page,
        int PerPage,
        GraphQlSort Sort,
        GraphQlFilters Filters,
        GraphQlTags? Tags);

    private sealed record GraphQlSort(string SortBy, string Order);

    private sealed record GraphQlFilters(bool Nsfw, bool? Animated, bool? DefaultZeroWidth);

    private sealed record GraphQlTags(string Match, IReadOnlyList<string> Tags);
}
