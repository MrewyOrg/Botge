using Ffi = uniffi.botge_client_uniffi;

namespace Botge.ViewModels;

/// <summary>Emote catalog, selection, and 7TV discovery for one server.</summary>
public sealed class EmotesModel : ObservableModel, IDisposable
{
    /// <summary>How long cached page-1 7TV discovery results stay fresh.</summary>
    public static readonly TimeSpan DiscoveryCacheTtl = TimeSpan.FromMinutes(2);

    /// <summary>Maximum discovery filter/mode combinations retained in memory.</summary>
    public const int MaxDiscoveryCacheEntries = 32;

    private readonly BotgeApi _api;
    private readonly SevenTvDiscovery _discovery;
    private readonly string _guildId;
    private readonly SnapshotCache? _cache;
    private readonly TimeProvider _clock;
    private readonly Ffi.CatalogSyncHandle _sync = new();
    private readonly Ffi.DiscoveryCacheHandle _discoveryCache = new(
        (ulong)DiscoveryCacheTtl.TotalSeconds,
        MaxDiscoveryCacheEntries);

    /// <summary>Creates the model for one server.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="discovery">The 7TV client.</param>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cache">Optional snapshot cache for startup hydration.</param>
    /// <param name="clock">Clock for discovery TTL checks. Tests may fix it.</param>
    public EmotesModel(
        BotgeApi api,
        SevenTvDiscovery discovery,
        string guildId,
        SnapshotCache? cache = null,
        TimeProvider? clock = null)
    {
        _api = api;
        _discovery = discovery;
        _guildId = guildId;
        _cache = cache;
        _clock = clock ?? TimeProvider.System;
        _ = _sync.SelectGuild(guildId);
    }

    /// <summary>The loaded catalog.</summary>
    public Catalog? Catalog { get; private set; }

    /// <summary>The search and filters.</summary>
    public EmoteFilter Filter { get; } = new();

    /// <summary>Emotes that pass the filter.</summary>
    public IReadOnlyList<CatalogEmote> Visible =>
        Catalog is null ? [] : Catalog.Emotes.Where(Filter.Matches).ToArray();

    /// <summary>Selected 7TV IDs, at most 12.</summary>
    public IReadOnlyList<string> Selected => _sync.SelectedIds();

    /// <summary>The latest discovery list resolved against the server catalog when loaded.</summary>
    public IReadOnlyList<CatalogEmote> Trending =>
        Catalog is null ? RawTrending : Catalog.Resolve(RawTrending);

    private IReadOnlyList<CatalogEmote> RawTrending { get; set; } = [];

    /// <summary>Resolved discovery emotes that also satisfy the current client filter.</summary>
    public IReadOnlyList<CatalogEmote> VisibleDiscovery =>
        [.. Trending.Where(Filter.Matches)];

    /// <summary>The 7TV ranking the discovery list is showing.</summary>
    public DiscoveryMode Discovery { get; private set; } = DiscoveryMode.Trending;

    /// <summary>The last discovery page that was stored. Pages start at 1.</summary>
    public int DiscoveryPage => checked((int)_discoveryCache.ActivePage());

    /// <summary>Whether 7TV has another discovery page after <see cref="DiscoveryPage"/>.</summary>
    public bool HasMoreDiscovery => _discoveryCache.HasMore();

    /// <summary>The last confirmation or error.</summary>
    public string? Status { get; private set; }

    /// <summary>Hydrates the catalog from the local snapshot cache when not yet loaded.</summary>
    /// <returns><see langword="true"/> when a cached catalog was applied.</returns>
    public bool LoadCached()
    {
        if (Catalog is not null || _cache?.Read<Catalog>($"catalog-{_guildId}") is not { } cached)
        {
            return false;
        }

        var epoch = _sync.BeginCatalogLoad();
        Catalog = cached;
        _ = _sync.ApplyCatalogPage(epoch, CoreBridge.ToFfi(cached));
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
        var epoch = _sync.BeginCatalogLoad();
        Catalog = await _api.CatalogAsync(_guildId, cancellationToken).ConfigureAwait(false);
        _ = _sync.ApplyCatalogPage(epoch, CoreBridge.ToFfi(Catalog));
        _cache?.Write($"catalog-{_guildId}", Catalog);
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
        if (!_sync.ToggleSelect(emoteId))
        {
            return false;
        }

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
        var results = await _api.ChangeEmotesAsync(_guildId, action, emoteIds, cancellationToken)
            .ConfigureAwait(false);
        _ = _sync.ApplyBatchResult([.. results.Select(CoreBridge.ToFfi)]);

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
        if (_discoveryCache.TryApplyCached(CoreBridge.ToFfi(mode), CoreBridge.ToFfi(Filter), NowSecs()) is not { } cached)
        {
            return false;
        }

        ApplyDiscoveryEmotes(mode, cached);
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
        var ffiMode = CoreBridge.ToFfi(mode);
        var ffiFilter = CoreBridge.ToFfi(Filter);
        var ticket = _discoveryCache.BeginRequest();
        if (page == 1
            && !forceRefresh
            && _discoveryCache.TryApplyCached(ffiMode, ffiFilter, NowSecs()) is { } cached)
        {
            ApplyDiscoveryEmotes(mode, cached);
            return;
        }

        var loaded = await _discovery.PageAsync(mode, page, Filter, cancellationToken).ConfigureAwait(false);
        var ffiPage = new Ffi.DiscoveryPage(
            (uint)Math.Max(0, loaded.PageCount),
            [.. loaded.Emotes.Select(CoreBridge.ToFfiDiscovery)]);
        if (_discoveryCache.ApplyPage(
                ticket,
                ffiMode,
                ffiFilter,
                (uint)Math.Max(1, page),
                ffiPage,
                NowSecs()) is not { } applied)
        {
            return;
        }

        ApplyDiscoveryEmotes(mode, applied);
    }

    /// <summary>Releases native discovery and sync handles.</summary>
    public void Dispose()
    {
        _sync.Dispose();
        _discoveryCache.Dispose();
    }

    private void ApplyDiscoveryEmotes(DiscoveryMode mode, Ffi.DiscoveryEmote[] emotes)
    {
        Discovery = mode;
        RawTrending = [.. emotes.Select(static emote =>
            CoreBridge.FromFfi(Ffi.BotgeClientUniffiMethods.DiscoveryEmoteToCatalog(emote)))];
        Notify(nameof(Discovery));
        Notify(nameof(DiscoveryPage));
        Notify(nameof(Trending));
        Notify(nameof(VisibleDiscovery));
        Notify(nameof(HasMoreDiscovery));
    }

    private ulong NowSecs() => (ulong)Math.Max(0L, _clock.GetUtcNow().ToUnixTimeSeconds());
}
