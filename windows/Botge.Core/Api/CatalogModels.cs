using System.Text.Json.Serialization;

namespace Botge.Api;

/// <summary>A server the signed-in user shares with Botge.</summary>
/// <param name="Id">The Discord server ID.</param>
/// <param name="Name">The server name.</param>
/// <param name="Icon">The icon URL, when the server has one.</param>
/// <param name="IsAdministrator">Whether the user administers the server.</param>
public sealed record SharedGuild(
    string Id,
    string Name,
    [property: JsonPropertyName("icon")] Uri? Icon,
    [property: JsonPropertyName("administrator")] bool IsAdministrator)
{
    /// <summary>The Discord CDN icon URL when valid HTTPS, or <see langword="null"/> otherwise.</summary>
    public Uri? SafeIconUrl => Icon is { IsAbsoluteUri: true, Scheme: "https", Host: "cdn.discordapp.com" }
        ? Icon
        : null;
}

/// <summary>Whether a batch adds or removes emotes.</summary>
public enum EmoteAction
{
    /// <summary>Add each emote.</summary>
    Add,

    /// <summary>Remove each emote.</summary>
    Remove,
}

/// <summary>The provider that owns an emote.</summary>
public enum EmoteSource
{
    /// <summary>7TV.</summary>
    [JsonStringEnumMemberName("7TV")]
    SevenTv,
}

/// <summary>One emote in a server catalog.</summary>
public sealed record CatalogEmote
{
    /// <summary>The name people type.</summary>
    public required string Name { get; init; }

    /// <summary>The owning provider.</summary>
    public required EmoteSource Source { get; init; }

    /// <summary>The catalog image path.</summary>
    public required string Image { get; init; }

    /// <summary>A larger image path, when the provider publishes one.</summary>
    public string? Preview { get; init; }

    /// <summary>Whether the provider advertises an animation.</summary>
    [JsonPropertyName("animated")]
    public required bool IsAnimated { get; init; }

    /// <summary>Whether the emote draws over the preceding emote.</summary>
    [JsonPropertyName("overlaying")]
    public bool IsOverlay { get; init; }

    /// <summary>Provider search tags.</summary>
    public IReadOnlyList<string> Tags { get; init; } = [];

    /// <summary>Whether the server added this emote individually.</summary>
    [JsonPropertyName("added")]
    public bool IsAdded { get; init; }

    /// <summary>The token used in /emote-compose, when the emote can be composed.</summary>
    public string? ComposeToken { get; init; }

    /// <summary>The 7TV emote ID, for 7TV emotes.</summary>
    [JsonPropertyName("sevenTVId")]
    public string? SevenTvId { get; init; }

    /// <summary>A stable identity within one catalog.</summary>
    public string Key => $"{Source}|{Image}";

    /// <summary>Labels that tag filters match.</summary>
    public IReadOnlyList<string> FilterTags
    {
        get
        {
            List<string> labels =
            [
                Source == EmoteSource.SevenTv ? "7TV" : Source.ToString(),
                IsAnimated ? "Animated" : "Static",
                IsOverlay ? "Overlaying" : "Regular",
            ];
            if (IsAdded)
            {
                labels.Add("Added");
            }

            foreach (var tag in Tags.Where(tag => !labels.Contains(tag, StringComparer.Ordinal)))
            {
                labels.Add(tag);
            }

            return labels;
        }
    }
}

/// <summary>A server catalog and what the member may do with it.</summary>
/// <param name="Emotes">Every emote, in catalog order.</param>
/// <param name="CanManageEmotes">Whether the member may add and remove emotes.</param>
/// <param name="CanComposeDiscovery">Whether unadded 7TV emotes can be composed.</param>
public sealed record Catalog(
    IReadOnlyList<CatalogEmote> Emotes,
    bool CanManageEmotes,
    bool CanComposeDiscovery)
{
    /// <summary>Applies the server's added state and compose token to a discovered emote.</summary>
    /// <param name="discovered">An entry from 7TV discovery.</param>
    /// <returns>The entry with the server's state applied.</returns>
    public CatalogEmote Resolve(CatalogEmote discovered)
    {
        if (discovered.SevenTvId is not { } id)
        {
            return discovered;
        }

        CatalogEmote? known = null;
        foreach (var emote in Emotes)
        {
            if (emote.SevenTvId == id)
            {
                known = emote;
                break;
            }
        }

        return ApplyKnown(discovered, id, known);
    }

    /// <summary>Applies the server's state to many discovered emotes, indexing the catalog once.</summary>
    /// <param name="discovered">Entries from 7TV discovery.</param>
    /// <returns>The entries in the same order with server state applied.</returns>
    public IReadOnlyList<CatalogEmote> Resolve(IReadOnlyList<CatalogEmote> discovered)
    {
        Dictionary<string, CatalogEmote> index = [with(StringComparer.Ordinal)];
        foreach (var emote in Emotes.Where(static emote => emote.SevenTvId is not null))
        {
            _ = index.TryAdd(emote.SevenTvId!, emote);
        }

        var resolved = new CatalogEmote[discovered.Count];
        for (var i = 0; i < discovered.Count; i++)
        {
            var entry = discovered[i];
            if (entry.SevenTvId is not { } id)
            {
                resolved[i] = entry;
                continue;
            }

            _ = index.TryGetValue(id, out var known);
            resolved[i] = ApplyKnown(entry, id, known);
        }

        return resolved;
    }

    private CatalogEmote ApplyKnown(CatalogEmote discovered, string sevenTvId, CatalogEmote? known)
    {
        var token = known?.ComposeToken ?? (CanComposeDiscovery ? $"7tv:{sevenTvId}" : null);
        return discovered with
        {
            IsAdded = known?.IsAdded ?? false,
            ComposeToken = token,
        };
    }
}

/// <summary>The outcome of one item in a batch emote change.</summary>
/// <param name="EmoteId">The 7TV emote ID.</param>
/// <param name="Succeeded">Whether the change was saved.</param>
/// <param name="Message">What happened.</param>
public sealed record EmoteChange(
    [property: JsonPropertyName("emoteId")] string EmoteId,
    [property: JsonPropertyName("ok")] bool Succeeded,
    string Message);

/// <summary>Narrows a catalog by animation.</summary>
public enum MotionFilter
{
    /// <summary>Every emote.</summary>
    Any,

    /// <summary>Only animated emotes.</summary>
    Animated,

    /// <summary>Only still emotes.</summary>
    Still,
}

/// <summary>Narrows a catalog by overlay.</summary>
public enum OverlayFilter
{
    /// <summary>Every emote.</summary>
    Any,

    /// <summary>Only overlay emotes.</summary>
    Overlaying,

    /// <summary>Only regular emotes.</summary>
    Regular,
}

/// <summary>Search and filter settings for a catalog.</summary>
public sealed class EmoteFilter
{
    /// <summary>Most tag terms one filter uses.</summary>
    public const int MaxTagTerms = 12;

    /// <summary>Text the emote name must contain, ignoring case.</summary>
    public string Query { get; set; } = "";

    /// <summary>Animated, still, or both.</summary>
    public MotionFilter Motion { get; set; } = MotionFilter.Any;

    /// <summary>Overlay, regular, or both.</summary>
    public OverlayFilter Overlay { get; set; } = OverlayFilter.Any;

    /// <summary>Show only emotes the server added individually.</summary>
    public bool ShowsOnlyAdded { get; set; }

    /// <summary>Comma-separated tag terms.</summary>
    public string Tags { get; set; } = "";

    /// <summary>How many filters besides the search text are active.</summary>
    public int ActiveCount =>
        (Motion != MotionFilter.Any ? 1 : 0)
        + (Overlay != OverlayFilter.Any ? 1 : 0)
        + (ShowsOnlyAdded ? 1 : 0)
        + (TagTerms.Count > 0 ? 1 : 0);

    /// <summary>The lowercased tag terms, at most <see cref="MaxTagTerms"/>.</summary>
    public IReadOnlyList<string> TagTerms =>
        [
            .. Tags.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)
                .Select(static term => System.Globalization.CultureInfo.InvariantCulture.TextInfo.ToLower(term))
                .Take(MaxTagTerms),
        ];

    /// <summary>Whether <paramref name="emote"/> passes every active filter.</summary>
    /// <param name="emote">A catalog emote.</param>
    /// <returns><see langword="true"/> when it should be shown.</returns>
    public bool Matches(CatalogEmote emote)
    {
        var search = Query.Trim();
        if (search.Length > 0 && !emote.Name.Contains(search, StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        if (Motion != MotionFilter.Any && emote.IsAnimated != (Motion == MotionFilter.Animated))
        {
            return false;
        }

        if (Overlay != OverlayFilter.Any && emote.IsOverlay != (Overlay == OverlayFilter.Overlaying))
        {
            return false;
        }

        if (ShowsOnlyAdded && !emote.IsAdded)
        {
            return false;
        }

        if (TagTerms.Count == 0)
        {
            return true;
        }

        var labels = emote.FilterTags;
        return TagTerms.All(term => labels.Any(label => label.Contains(term, StringComparison.OrdinalIgnoreCase)));
    }
}

/// <summary>Checks 7TV emote IDs.</summary>
public static class SevenTvId
{
    /// <summary>Whether <paramref name="id"/> is a 24-digit hex or 26-character alphanumeric ID.</summary>
    /// <param name="id">The candidate ID.</param>
    /// <returns><see langword="true"/> when the ID is accepted.</returns>
    public static bool IsValid(string id)
    {
        var span = id.AsSpan();
        return id.Length switch
        {
            24 => !span.ContainsAnyExcept(CharSets.HexDigits),
            26 => !span.ContainsAnyExcept(CharSets.AsciiAlphanumeric),
            _ => false,
        };
    }
}
