using System.Net.Http.Headers;
using System.Text;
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
            Content = new StringContent(RequestBody(mode, page, filter), Encoding.UTF8, "application/json"),
        };
        request.Headers.Accept.Add(new MediaTypeWithQualityHeaderValue("application/json"));
        try
        {
            using var response = await _http.SendAsync(request, cancellationToken).ConfigureAwait(false);
            if ((int)response.StatusCode is < 200 or > 299)
            {
                throw new ApiException(ApiFailure.Unavailable, "7TV is unavailable. Try again shortly.");
            }

            var body = await response.Content.ReadAsStringAsync(cancellationToken).ConfigureAwait(false);
            return Parse(body);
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
    public static string RequestBody(DiscoveryMode mode, int page, EmoteFilter filter)
    {
        var filters = new Dictionary<string, object?> { ["nsfw"] = false };
        if (filter.Motion != MotionFilter.Any)
        {
            filters["animated"] = filter.Motion == MotionFilter.Animated;
        }

        if (filter.Overlay != OverlayFilter.Any)
        {
            filters["defaultZeroWidth"] = filter.Overlay == OverlayFilter.Overlaying;
        }

        var variables = new Dictionary<string, object?>
        {
            ["query"] = filter.Query.Trim(),
            ["page"] = page,
            ["perPage"] = PageSize,
            ["sort"] = new Dictionary<string, string>
            {
                ["sortBy"] = mode == DiscoveryMode.Top ? "TOP_ALL_TIME" : "TRENDING_WEEKLY",
                ["order"] = "DESCENDING",
            },
            ["filters"] = filters,
        };
        if (filter.TagTerms.Count > 0)
        {
            variables["tags"] = new Dictionary<string, object> { ["match"] = "ALL", ["tags"] = filter.TagTerms };
        }

        return JsonSerializer.Serialize(new Dictionary<string, object?> { ["query"] = QueryText, ["variables"] = variables });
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

            var emotes = new List<CatalogEmote>();
            foreach (var item in search.GetProperty("items").EnumerateArray())
            {
                if (TryEmote(item, out var emote))
                {
                    emotes.Add(emote);
                }
            }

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

    private static bool TryEmote(JsonElement item, out CatalogEmote emote)
    {
        emote = null!;
        if (item.ValueKind != JsonValueKind.Object)
        {
            return false;
        }

        if (!item.TryGetProperty("id", out var idElement)
            || idElement.ValueKind != JsonValueKind.String
            || idElement.GetString() is not { } id
            || !SevenTvId.IsValid(id))
        {
            return false;
        }

        if (!item.TryGetProperty("defaultName", out var nameElement)
            || nameElement.ValueKind != JsonValueKind.String
            || nameElement.GetString() is not { } name
            || !Acceptable(name))
        {
            return false;
        }

        if (!item.TryGetProperty("flags", out var flags) || flags.ValueKind != JsonValueKind.Object)
        {
            return false;
        }

        if (TryFlag(flags, "nsfw") is not false
            || TryFlag(flags, "private") is not false
            || TryFlag(flags, "publicListed") is not true
            || TryFlag(flags, "animated") is not { } isAnimated)
        {
            return false;
        }

        var isOverlay = TryFlag(flags, "defaultZeroWidth") is true;
        var urls = new HashSet<string>(StringComparer.Ordinal);
        if (item.TryGetProperty("images", out var images) && images.ValueKind == JsonValueKind.Array)
        {
            foreach (var image in images.EnumerateArray())
            {
                if (image.ValueKind == JsonValueKind.Object
                    && image.TryGetProperty("url", out var url)
                    && url.ValueKind == JsonValueKind.String
                    && url.GetString() is { } text)
                {
                    urls.Add(text);
                }
            }
        }

        var tile = ImagePath(urls, id, ["2x", "1x", "3x", "4x"]);
        if (tile is null)
        {
            return false;
        }

        var preview = ImagePath(urls, id, ["4x", "3x", "2x", "1x"]);
        emote = new CatalogEmote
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
        return true;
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
        var tags = new List<string>();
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

    private static string? ImagePath(HashSet<string> urls, string id, IReadOnlyList<string> sizes)
    {
        foreach (var size in sizes)
        {
            foreach (var format in new[] { "webp", "avif", "png", "gif" })
            {
                var path = $"/emote/{id}/{size}.{format}";
                if (urls.Contains("https://cdn.7tv.app" + path))
                {
                    return "/7tv-cdn" + path;
                }
            }
        }

        return null;
    }
}
