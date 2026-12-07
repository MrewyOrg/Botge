using System.Globalization;

namespace Botge.ViewModels;

/// <summary>Emote catalog, selection, and 7TV discovery for one server.</summary>
/// <param name="api">The app API.</param>
/// <param name="discovery">The 7TV client.</param>
/// <param name="guildId">The Discord server ID.</param>
/// <param name="cache">Optional snapshot cache for startup hydration.</param>
/// <param name="clock">Clock for discovery TTL checks. Tests may fix it.</param>
public sealed class EmotesModel(
    BotgeApi api,
    SevenTvDiscovery discovery,
    string guildId,
    SnapshotCache? cache = null,
    TimeProvider? clock = null) : ObservableModel
{
    /// <summary>How long cached page-1 7TV discovery results stay fresh.</summary>
    public static readonly TimeSpan DiscoveryCacheTtl = TimeSpan.FromMinutes(2);

    /// <summary>Maximum discovery filter/mode combinations retained in memory.</summary>
    public const int MaxDiscoveryCacheEntries = 32;

    private readonly TimeProvider _clock = clock ?? TimeProvider.System;
    private readonly HashSet<string> _selected = [with(StringComparer.Ordinal)];
    private readonly Dictionary<string, DiscoveryState> _discoveryCache = [with(StringComparer.Ordinal)];
    private IReadOnlyList<CatalogEmote> _trending = [];
    private int _discoveryPageCount;
    private int _discoveryTicket;

    /// <summary>The loaded catalog.</summary>
    public Catalog? Catalog { get; private set; }

    /// <summary>The search and filters.</summary>
    public EmoteFilter Filter { get; } = new();

    /// <summary>Emotes that pass the filter.</summary>
    public IReadOnlyList<CatalogEmote> Visible =>
        Catalog is null ? [] : Catalog.Emotes.Where(Filter.Matches).ToArray();

    /// <summary>Selected 7TV IDs, at most 12.</summary>
    public IReadOnlyList<string> Selected => [.. _selected];

    /// <summary>The latest discovery list resolved against the server catalog when loaded.</summary>
    public IReadOnlyList<CatalogEmote> Trending =>
        Catalog is null ? _trending : Catalog.Resolve(_trending);

    /// <summary>Resolved discovery emotes that also satisfy the current client filter.</summary>
    public IReadOnlyList<CatalogEmote> VisibleDiscovery =>
        [.. Trending.Where(Filter.Matches)];

    /// <summary>The 7TV ranking the discovery list is showing.</summary>
    public DiscoveryMode Discovery { get; private set; } = DiscoveryMode.Trending;

    /// <summary>The last discovery page that was stored. Pages start at 1.</summary>
    public int DiscoveryPage { get; private set; }

    /// <summary>Whether 7TV has another discovery page after <see cref="DiscoveryPage"/>.</summary>
    public bool HasMoreDiscovery => DiscoveryPage < _discoveryPageCount;

    /// <summary>The last confirmation or error.</summary>
    public string? Status { get; private set; }

    /// <summary>Hydrates the catalog from the local snapshot cache when not yet loaded.</summary>
    /// <returns><see langword="true"/> when a cached catalog was applied.</returns>
    public bool LoadCached()
    {
        if (Catalog is not null || cache?.Read<Catalog>($"catalog-{guildId}") is not { } cached)
        {
            return false;
        }

        Catalog = cached;
        Notify(nameof(Catalog));
        Notify(nameof(Visible));
        Notify(nameof(Trending));
        Notify(nameof(VisibleDiscovery));
        return true;
    }

    /// <summary>Loads the catalog.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the catalog is stored.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        Catalog = await api.CatalogAsync(guildId, cancellationToken).ConfigureAwait(false);
        cache?.Write($"catalog-{guildId}", Catalog);
        Notify(nameof(Catalog));
        Notify(nameof(Visible));
        Notify(nameof(Trending));
        Notify(nameof(VisibleDiscovery));
    }

    /// <summary>Toggles selection of one emote, up to 12.</summary>
    /// <param name="emoteId">The 7TV emote ID.</param>
    /// <returns><see langword="true"/> when the selection changed.</returns>
    public bool Toggle(string emoteId)
    {
        if (_selected.Remove(emoteId))
        {
            Notify(nameof(Selected));
            return true;
        }

        if (_selected.Count >= BotgeApi.MaxBatch)
        {
            return false;
        }

        _ = _selected.Add(emoteId);
        Notify(nameof(Selected));
        return true;
    }

    /// <summary>Adds or removes the selection in one batch. Failed IDs stay selected.</summary>
    /// <param name="action">Add or remove.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the catalog is reloaded.</returns>
    public Task ApplySelectionAsync(EmoteAction action, CancellationToken cancellationToken = default) =>
        ApplyAsync(action, Selected, cancellationToken);

    /// <summary>Adds or removes the given emotes in one batch. Failed IDs stay selected.</summary>
    /// <param name="action">Add or remove.</param>
    /// <param name="emoteIds">Distinct 7TV emote IDs, at most 12.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the catalog is reloaded.</returns>
    public async Task ApplyAsync(
        EmoteAction action,
        IReadOnlyList<string> emoteIds,
        CancellationToken cancellationToken = default)
    {
        var results = await api.ChangeEmotesAsync(guildId, action, emoteIds, cancellationToken).ConfigureAwait(false);
        foreach (var result in results.Where(static result => result.Succeeded))
        {
            _ = _selected.Remove(result.EmoteId);
        }

        Status = string.Join(" ", results.Select(static result => result.Message));
        try
        {
            await LoadAsync(cancellationToken).ConfigureAwait(false);
        }
        finally
        {
            Notify(nameof(Selected));
            Notify(nameof(Status));
        }
    }

    /// <summary>Clears cached 7TV discovery pages.</summary>
    public void ClearDiscoveryCache() => _discoveryCache.Clear();

    /// <summary>Applies cached discovery results for <paramref name="mode"/> and the active filter, if present and fresh.</summary>
    /// <param name="mode">Trending or top.</param>
    /// <returns><see langword="true"/> when cached discovery emotes were applied.</returns>
    public bool TryApplyCachedDiscovery(DiscoveryMode mode)
    {
        if (!_discoveryCache.TryGetValue(DiscoveryKey(mode, Filter), out var cached) || !IsFresh(cached))
        {
            return false;
        }

        ApplyDiscoveryState(mode, cached);
        return true;
    }

    /// <summary>Loads one trending page from 7TV.</summary>
    /// <param name="page">The one-based page number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the page is stored.</returns>
    public Task LoadTrendingAsync(int page, CancellationToken cancellationToken = default) =>
        LoadDiscoveryAsync(DiscoveryMode.Trending, page, forceRefresh: false, cancellationToken);

    /// <summary>Loads one 7TV discovery page. Page 1 replaces the list. A later page appends.</summary>
    /// <param name="mode">Trending or top.</param>
    /// <param name="page">The one-based page number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the page is stored.</returns>
    public Task LoadDiscoveryAsync(
        DiscoveryMode mode,
        int page,
        CancellationToken cancellationToken = default) =>
        LoadDiscoveryAsync(mode, page, forceRefresh: false, cancellationToken);

    /// <summary>Loads one 7TV discovery page, optionally bypassing the page-1 TTL cache.</summary>
    /// <param name="mode">Trending or top.</param>
    /// <param name="page">The one-based page number.</param>
    /// <param name="forceRefresh">Whether to ignore fresh cached page-1 results.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the page is stored.</returns>
    public async Task LoadDiscoveryAsync(
        DiscoveryMode mode,
        int page,
        bool forceRefresh,
        CancellationToken cancellationToken = default)
    {
        var key = DiscoveryKey(mode, Filter);
        var ticket = Interlocked.Increment(ref _discoveryTicket);
        if (page == 1
            && !forceRefresh
            && _discoveryCache.TryGetValue(key, out var cached)
            && IsFresh(cached))
        {
            ApplyDiscoveryState(mode, cached);
            return;
        }

        var loaded = await discovery.PageAsync(mode, page, Filter, cancellationToken).ConfigureAwait(false);
        if (ticket != _discoveryTicket)
        {
            return;
        }

        var replace = page == 1 || mode != Discovery;
        var merged = MergeDiscovery(replace ? [] : _trending, loaded.Emotes);
        var now = _clock.GetUtcNow();
        if (replace)
        {
            StoreDiscoveryState(key, new DiscoveryState([.. merged], page, loaded.PageCount, now));
        }
        else if (_discoveryCache.TryGetValue(key, out var existing))
        {
            existing.RawEmotes.Clear();
            existing.RawEmotes.AddRange(merged);
            existing.Page = page;
            existing.PageCount = loaded.PageCount;
            existing.LoadedAt = now;
        }
        else
        {
            StoreDiscoveryState(key, new DiscoveryState([.. merged], page, loaded.PageCount, now));
        }

        Discovery = mode;
        DiscoveryPage = page;
        _discoveryPageCount = loaded.PageCount;
        _trending = merged;
        NotifyDiscovery();
    }

    private void ApplyDiscoveryState(DiscoveryMode mode, DiscoveryState state)
    {
        Discovery = mode;
        DiscoveryPage = state.Page;
        _discoveryPageCount = state.PageCount;
        _trending = [.. state.RawEmotes];
        NotifyDiscovery();
    }

    private void NotifyDiscovery()
    {
        Notify(nameof(Discovery));
        Notify(nameof(DiscoveryPage));
        Notify(nameof(Trending));
        Notify(nameof(VisibleDiscovery));
        Notify(nameof(HasMoreDiscovery));
    }

    private static CatalogEmote[] MergeDiscovery(
        IReadOnlyList<CatalogEmote> existing,
        IReadOnlyList<CatalogEmote> incoming)
    {
        HashSet<string> seen = [with(StringComparer.Ordinal)];
        List<CatalogEmote> merged = [with(existing.Count + incoming.Count)];
        foreach (var item in existing.Concat(incoming).Where(item => item.SevenTvId is not { } id || seen.Add(id)))
        {
            merged.Add(item);
        }

        return [.. merged];
    }

    private void StoreDiscoveryState(string key, DiscoveryState state)
    {
        var now = _clock.GetUtcNow();
        List<string> expired = [];
        foreach (var (entryKey, entry) in _discoveryCache)
        {
            if (now - entry.LoadedAt >= DiscoveryCacheTtl)
            {
                expired.Add(entryKey);
            }
        }

        foreach (var entryKey in expired)
        {
            _ = _discoveryCache.Remove(entryKey);
        }

        while (_discoveryCache.Count >= MaxDiscoveryCacheEntries && !_discoveryCache.ContainsKey(key))
        {
            string? oldestKey = null;
            var oldestTime = DateTimeOffset.MaxValue;
            foreach (var (entryKey, entry) in _discoveryCache)
            {
                if (entry.LoadedAt < oldestTime)
                {
                    oldestTime = entry.LoadedAt;
                    oldestKey = entryKey;
                }
            }

            if (oldestKey is null)
            {
                break;
            }

            _ = _discoveryCache.Remove(oldestKey);
        }

        _discoveryCache[key] = state;
    }

    private bool IsFresh(DiscoveryState cached) =>
        cached.Page >= 1 && (_clock.GetUtcNow() - cached.LoadedAt) < DiscoveryCacheTtl;

    private static string DiscoveryKey(DiscoveryMode mode, EmoteFilter filter) =>
        string.Create(
            CultureInfo.InvariantCulture,
            $"{(int)mode}|{filter.Query.Trim()}|{filter.Tags.Trim()}|{(int)filter.Motion}|{(int)filter.Overlay}");

    private sealed class DiscoveryState(
        List<CatalogEmote> rawEmotes,
        int page,
        int pageCount,
        DateTimeOffset loadedAt)
    {
        public List<CatalogEmote> RawEmotes { get; } = rawEmotes;
        public int Page { get; set; } = page;
        public int PageCount { get; set; } = pageCount;
        public DateTimeOffset LoadedAt { get; set; } = loadedAt;
    }
}
