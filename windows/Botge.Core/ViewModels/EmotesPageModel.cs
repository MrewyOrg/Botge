using System.Globalization;

namespace Botge.ViewModels;

/// <summary>Which list the Emotes page shows.</summary>
public enum EmoteListSource
{
    /// <summary>The server's full emote catalog.</summary>
    Server,

    /// <summary>Only emotes added to the server individually.</summary>
    Added,

    /// <summary>7TV's trending ranking.</summary>
    Trending,

    /// <summary>7TV's all-time top ranking.</summary>
    Top,
}

/// <summary>How a discovery page load ended.</summary>
public enum DiscoveryLoadOutcome
{
    /// <summary>Nothing was requested: no catalog, not a discovery list, or no further page.</summary>
    Skipped,

    /// <summary>Fresh cached results were applied without a request.</summary>
    Cached,

    /// <summary>The page loaded and is still the current request.</summary>
    Loaded,

    /// <summary>A newer tab, server, search, or request replaced this one.</summary>
    Superseded,

    /// <summary>The request failed while it was still current; see <see cref="DiscoveryLoad.Error"/>.</summary>
    Failed,
}

/// <summary>The result of a discovery page load.</summary>
/// <param name="Outcome">How the load ended.</param>
/// <param name="Error">The message to show when <paramref name="Outcome"/> is <see cref="DiscoveryLoadOutcome.Failed"/>.</param>
/// <param name="FillAgain">Whether the page should check again that the list fills the view.</param>
public sealed record DiscoveryLoad(DiscoveryLoadOutcome Outcome, string? Error = null, bool FillAgain = false);

/// <summary>What the Emotes page's selection bar shows.</summary>
/// <param name="SelectToggleVisible">Whether the select toggle is shown; only emote managers see it.</param>
/// <param name="BarVisible">Whether the selection bar is shown.</param>
/// <param name="CountText">The selected-count text.</param>
/// <param name="AddVisible">Whether the Add button is shown.</param>
/// <param name="AddEnabled">Whether any selected emote can be added.</param>
/// <param name="RemoveEnabled">Whether any selected emote can be removed.</param>
public sealed record SelectionBarState(
    bool SelectToggleVisible,
    bool BarVisible,
    string CountText,
    bool AddVisible,
    bool AddEnabled,
    bool RemoveEnabled);

/// <summary>What the Emotes page's compose bar shows.</summary>
/// <param name="Visible">Whether the bar is shown.</param>
/// <param name="CountText">The layer count out of the maximum.</param>
/// <param name="Labels">One removable label per layer, in order.</param>
public sealed record ComposeBarState(bool Visible, string CountText, IReadOnlyList<string> Labels);

/// <summary>The result of adding or removing emotes from the Emotes page.</summary>
/// <param name="Applied">Whether a request was sent.</param>
/// <param name="Status">The confirmation to show, if any.</param>
public sealed record EmoteChangeResult(bool Applied, string? Status);

/// <summary>
/// Non-visual state of the Emotes page: the shown list, stale-request generations, the search debounce,
/// discovery paging and fill decisions, selection, and the compose bar.
/// </summary>
/// <param name="clock">Clock for the search debounce. Tests may replace it.</param>
public sealed class EmotesPageModel(TimeProvider? clock = null) : IDisposable
{
    /// <summary>Pages loaded in a row only to fill a view that does not scroll yet.</summary>
    public const int MaxAutoFillBurst = 16;

    /// <summary>How long typing must pause before a discovery search is sent.</summary>
    public static readonly TimeSpan SearchDebounce = TimeSpan.FromMilliseconds(350);

    /// <summary>A list with at most this much scrollable height counts as not scrolling.</summary>
    private const double ScrollSlack = 40;

    /// <summary>The next page loads once the view is this close to the end.</summary>
    private const double LoadAhead = 320;

    private readonly TimeProvider _clock = clock ?? TimeProvider.System;
    private CancellationTokenSource? _search;
    private CancellationTokenSource? _discovery;
    private int _guildGeneration;
    private int _sourceGeneration;
    private int _activeDiscoveryRequestId;
    private int _activeLoads;

    /// <summary>Raised when <see cref="IsLoadingPage"/> changes.</summary>
    public event EventHandler? LoadingPageChanged;

    /// <summary>Raised when <see cref="IsLoading"/> may have changed.</summary>
    public event EventHandler? LoadingChanged;

    /// <summary>The list being shown.</summary>
    public EmoteListSource Source { get; private set; } = EmoteListSource.Server;

    /// <summary>Whether the list comes from 7TV discovery.</summary>
    public bool IsDiscoverySource => Source is EmoteListSource.Trending or EmoteListSource.Top;

    /// <summary>The 7TV ranking for the current list.</summary>
    public DiscoveryMode ActiveDiscoveryMode =>
        Source == EmoteListSource.Top ? DiscoveryMode.Top : DiscoveryMode.Trending;

    /// <summary>Increments on every server switch, so a load can tell it was overtaken.</summary>
    public int GuildGeneration => _guildGeneration;

    /// <summary>Increments on every list switch, so a load can tell it was overtaken.</summary>
    public int SourceGeneration => _sourceGeneration;

    /// <summary>Whether a discovery page request is in flight.</summary>
    public bool IsLoadingPage { get; private set; }

    /// <summary>Whether any load is in flight.</summary>
    public bool IsLoading => _activeLoads > 0;

    /// <summary>Pages loaded in a row only to fill the view.</summary>
    public int AutoFillBurst { get; private set; }

    /// <summary>Maps a source bar tag to its list.</summary>
    /// <param name="tag">The selected item's tag.</param>
    /// <returns>The list; anything unknown is the server list.</returns>
    public static EmoteListSource ParseSource(string? tag) => tag switch
    {
        "Added" => EmoteListSource.Added,
        "Trending" => EmoteListSource.Trending,
        "Top" => EmoteListSource.Top,
        _ => EmoteListSource.Server,
    };

    /// <summary>Switches the list, cancelling the search and discovery requests of the previous one.</summary>
    /// <param name="next">The list to show.</param>
    /// <returns>The new source generation, or <see langword="null"/> when <paramref name="next"/> is already shown.</returns>
    public int? SelectSource(EmoteListSource next)
    {
        if (next == Source)
        {
            return null;
        }

        Source = next;
        var generation = Interlocked.Increment(ref _sourceGeneration);
        CancelSearch();
        CancelDiscovery();
        AutoFillBurst = 0;
        return generation;
    }

    /// <summary>Starts a server switch, cancelling the search and discovery requests of the previous one.</summary>
    /// <returns>The new guild generation.</returns>
    public int BeginGuild()
    {
        var generation = Interlocked.Increment(ref _guildGeneration);
        CancelSearch();
        CancelDiscovery();
        AutoFillBurst = 0;
        return generation;
    }

    /// <summary>Starts a reload, cancelling discovery requests in flight.</summary>
    public void BeginReload()
    {
        CancelDiscovery();
        AutoFillBurst = 0;
    }

    /// <summary>Copies the page's filter controls into <paramref name="filter"/>.</summary>
    /// <param name="filter">The catalog filter to update.</param>
    /// <param name="query">The search text.</param>
    /// <param name="tags">The tag text.</param>
    /// <param name="motion">The selected motion filter, if any.</param>
    /// <param name="overlay">The selected overlay filter, if any.</param>
    public void ApplyFilters(EmoteFilter filter, string query, string tags, object? motion, object? overlay)
    {
        ArgumentNullException.ThrowIfNull(filter);
        filter.Query = query;
        filter.Tags = tags;
        filter.Motion = Motion(motion);
        filter.Overlay = Overlay(overlay);
        filter.ShowsOnlyAdded = Source == EmoteListSource.Added;
        AutoFillBurst = 0;
    }

    /// <summary>The motion filter a picker item stands for.</summary>
    /// <param name="selected">The picker's selected item.</param>
    /// <returns>The filter; anything else is <see cref="MotionFilter.Any"/>.</returns>
    public static MotionFilter Motion(object? selected) => selected is MotionFilter motion ? motion : MotionFilter.Any;

    /// <summary>The overlay filter a picker item stands for.</summary>
    /// <param name="selected">The picker's selected item.</param>
    /// <returns>The filter; anything else is <see cref="OverlayFilter.Any"/>.</returns>
    public static OverlayFilter Overlay(object? selected) => selected is OverlayFilter overlay ? overlay : OverlayFilter.Any;

    /// <summary>Starts a new debounced search, cancelling the previous one.</summary>
    /// <returns>A token cancelled when the next keystroke, list, or server replaces this search.</returns>
    public CancellationToken RestartSearch()
    {
        CancelSearch();
        _search = new CancellationTokenSource();
        return _search.Token;
    }

    /// <summary>Cancels the pending search.</summary>
    public void CancelSearch()
    {
        _search?.Cancel();
        _search?.Dispose();
        _search = null;
    }

    /// <summary>Waits out <see cref="SearchDebounce"/>.</summary>
    /// <param name="cancellationToken">The search's token.</param>
    /// <returns><see langword="true"/> when the wait ended without another keystroke.</returns>
    public async Task<bool> DebounceAsync(CancellationToken cancellationToken)
    {
        try
        {
            await Task.Delay(SearchDebounce, _clock, cancellationToken).ConfigureAwait(true);
            return true;
        }
        catch (OperationCanceledException)
        {
            return false;
        }
    }

    /// <summary>Counts a load toward <see cref="IsLoading"/>.</summary>
    public void BeginLoading()
    {
        _activeLoads++;
        LoadingChanged?.Invoke(this, EventArgs.Empty);
    }

    /// <summary>Ends a load started with <see cref="BeginLoading"/>.</summary>
    public void EndLoading()
    {
        _activeLoads = Math.Max(0, _activeLoads - 1);
        LoadingChanged?.Invoke(this, EventArgs.Empty);
    }

    /// <summary>Whether a load started under these generations still applies.</summary>
    /// <param name="sourceGeneration">The source generation the load started under.</param>
    /// <returns><see langword="true"/> when no list switch happened since.</returns>
    public bool IsCurrentSource(int sourceGeneration) => sourceGeneration == _sourceGeneration;

    /// <summary>Whether a load started under these generations still applies.</summary>
    /// <param name="sourceGeneration">The source generation the load started under.</param>
    /// <param name="guildGeneration">The guild generation the load started under.</param>
    /// <returns><see langword="true"/> when no list or server switch happened since.</returns>
    public bool IsCurrent(int sourceGeneration, int guildGeneration) =>
        sourceGeneration == _sourceGeneration && guildGeneration == _guildGeneration;

    /// <summary>Cancels the discovery request in flight and clears <see cref="IsLoadingPage"/>.</summary>
    public void CancelDiscovery()
    {
        _ = Interlocked.Increment(ref _activeDiscoveryRequestId);
        _discovery?.Cancel();
        _discovery?.Dispose();
        _discovery = null;
        IsLoadingPage = false;
    }

    /// <summary>Whether the discovery footer's loading ring shows.</summary>
    /// <param name="shownCount">How many emotes the list shows.</param>
    /// <returns><see langword="true"/> while a page loads below a non-empty discovery list.</returns>
    public bool ShowsDiscoveryFooter(int shownCount) => IsDiscoverySource && IsLoadingPage && shownCount > 0;

    /// <summary>The discovery emotes not yet shown.</summary>
    /// <param name="visible">The filtered discovery list.</param>
    /// <param name="shownCount">How many of them the list shows.</param>
    /// <returns>The emotes after the first <paramref name="shownCount"/>.</returns>
    public static IEnumerable<CatalogEmote> Unshown(IReadOnlyList<CatalogEmote> visible, int shownCount)
    {
        ArgumentNullException.ThrowIfNull(visible);
        for (var index = shownCount; index < visible.Count; index++)
        {
            yield return visible[index];
        }
    }

    /// <summary>Loads the first page of the current ranking, unless fresh results are cached.</summary>
    /// <param name="emotes">The server's emotes, or <see langword="null"/> before they load.</param>
    /// <param name="forceRefresh">Whether to ignore cached results.</param>
    /// <param name="cancellationToken">Cancels the request, for example on the next keystroke.</param>
    /// <returns>How the load ended.</returns>
    /// <exception cref="OperationCanceledException">The request was cancelled.</exception>
    /// <exception cref="ApiException">7TV could not be reached or refused the request.</exception>
    public async Task<DiscoveryLoadOutcome> LoadRankingAsync(
        EmotesModel? emotes,
        bool forceRefresh = false,
        CancellationToken cancellationToken = default)
    {
        if (emotes is null || !IsDiscoverySource)
        {
            return DiscoveryLoadOutcome.Skipped;
        }

        var mode = ActiveDiscoveryMode;
        if (!forceRefresh && emotes.TryApplyCachedDiscovery(mode))
        {
            return DiscoveryLoadOutcome.Cached;
        }

        var sourceGeneration = _sourceGeneration;
        var guildGeneration = _guildGeneration;
        var (requestId, pageToken) = BeginDiscoveryRequest(cancellationToken);
        try
        {
            await emotes.LoadDiscoveryAsync(mode, page: 1, forceRefresh, pageToken).ConfigureAwait(true);
            return pageToken.IsCancellationRequested || !IsCurrent(sourceGeneration, guildGeneration)
                ? DiscoveryLoadOutcome.Superseded
                : DiscoveryLoadOutcome.Loaded;
        }
        finally
        {
            EndDiscoveryRequest(requestId);
        }
    }

    /// <summary>Loads the next discovery page when there is one and no page is loading.</summary>
    /// <param name="emotes">The server's emotes, or <see langword="null"/> before they load.</param>
    /// <returns>How the load ended; a failure that was overtaken counts as superseded.</returns>
    public async Task<DiscoveryLoad> LoadNextPageAsync(EmotesModel? emotes)
    {
        if (IsLoadingPage || emotes is null || !IsDiscoverySource || !emotes.HasMoreDiscovery)
        {
            return new DiscoveryLoad(DiscoveryLoadOutcome.Skipped);
        }

        var mode = ActiveDiscoveryMode;
        var nextPage = emotes.DiscoveryPage + 1;
        var sourceGeneration = _sourceGeneration;
        var guildGeneration = _guildGeneration;
        var (requestId, pageToken) = BeginDiscoveryRequest();
        BeginLoading();
        var outcome = DiscoveryLoadOutcome.Superseded;
        string? error = null;
        try
        {
            await emotes.LoadDiscoveryAsync(mode, nextPage, forceRefresh: false, pageToken).ConfigureAwait(true);
            if (!pageToken.IsCancellationRequested && IsCurrent(sourceGeneration, guildGeneration))
            {
                outcome = DiscoveryLoadOutcome.Loaded;
            }
        }
        catch (OperationCanceledException)
        {
            // A tab change or new search replaced this page request.
        }
        catch (ApiException exception) when (IsCurrent(sourceGeneration, guildGeneration))
        {
            outcome = DiscoveryLoadOutcome.Failed;
            error = exception.Message;
        }
        catch (ApiException)
        {
            // A tab or server change made this failure irrelevant.
        }
        finally
        {
            EndDiscoveryRequest(requestId);
            EndLoading();
        }

        return new DiscoveryLoad(
            outcome,
            error,
            FillAgain: outcome == DiscoveryLoadOutcome.Loaded && requestId == _activeDiscoveryRequestId);
    }

    /// <summary>Decides whether a scroll should load the next discovery page.</summary>
    /// <param name="scrollableHeight">The scroller's scrollable height.</param>
    /// <param name="verticalOffset">The scroller's vertical offset.</param>
    /// <param name="hasMore">Whether 7TV has another page.</param>
    /// <returns><see langword="true"/> when the next page should load.</returns>
    public bool ShouldLoadOnScroll(double scrollableHeight, double verticalOffset, bool hasMore)
    {
        if (IsLoadingPage || !IsDiscoverySource || !hasMore)
        {
            return false;
        }

        if (scrollableHeight > ScrollSlack)
        {
            AutoFillBurst = 0;
        }

        return scrollableHeight <= ScrollSlack || verticalOffset >= scrollableHeight - LoadAhead;
    }

    /// <summary>Decides whether to load another page so the list fills the view, counting the burst.</summary>
    /// <param name="scrollableHeight">The scroller's scrollable height.</param>
    /// <param name="verticalOffset">The scroller's vertical offset.</param>
    /// <param name="hasMore">Whether 7TV has another page.</param>
    /// <returns><see langword="true"/> when the next page should load.</returns>
    public bool ShouldFill(double scrollableHeight, double verticalOffset, bool hasMore)
    {
        if (!hasMore || AutoFillBurst >= MaxAutoFillBurst)
        {
            return false;
        }

        if (scrollableHeight > ScrollSlack && verticalOffset < scrollableHeight - LoadAhead)
        {
            AutoFillBurst = 0;
            return false;
        }

        AutoFillBurst++;
        return true;
    }

    /// <summary>Restarts the fill burst, for example after the view was resized.</summary>
    public void ResetFill() => AutoFillBurst = 0;

    /// <summary>The distinct 7TV IDs of the selected emotes that are, or are not, added, at most one batch.</summary>
    /// <param name="selected">The selected items.</param>
    /// <param name="isAdded">Whether to choose added emotes (to remove) or the others (to add).</param>
    /// <returns>The 7TV IDs.</returns>
    public static string[] Chosen(IEnumerable<object> selected, bool isAdded) =>
    [
        .. selected
            .OfType<CatalogEmote>()
            .Where(emote => emote.IsAdded == isAdded)
            .Select(static emote => emote.SevenTvId)
            .OfType<string>()
            .Distinct(StringComparer.Ordinal)
            .Take(BotgeApi.MaxBatch),
    ];

    /// <summary>What the selection bar shows.</summary>
    /// <param name="canManage">Whether the user may manage the server's emotes.</param>
    /// <param name="selecting">Whether the select toggle is on and the list allows multiple selection.</param>
    /// <param name="selected">The selected items.</param>
    /// <returns>The bar's state.</returns>
    public SelectionBarState SelectionBar(bool canManage, bool selecting, IReadOnlyCollection<object> selected)
    {
        ArgumentNullException.ThrowIfNull(selected);
        return !canManage || !selecting
            ? new SelectionBarState(canManage, BarVisible: false, "", AddVisible: true, AddEnabled: false, RemoveEnabled: false)
            : new SelectionBarState(
            SelectToggleVisible: true,
            BarVisible: true,
            string.Create(CultureInfo.InvariantCulture, $"{selected.Count} selected"),
            AddVisible: Source != EmoteListSource.Added,
            AddEnabled: Chosen(selected, isAdded: false).Length > 0,
            RemoveEnabled: Chosen(selected, isAdded: true).Length > 0);
    }

    /// <summary>What the compose bar shows.</summary>
    /// <param name="composition">The composition being built.</param>
    /// <returns>The bar's state.</returns>
    public static ComposeBarState ComposeBar(Composition composition)
    {
        ArgumentNullException.ThrowIfNull(composition);
        var layers = composition.Layers;
        return new ComposeBarState(
            layers.Count > 0,
            string.Create(CultureInfo.InvariantCulture, $"{layers.Count} / {Composition.MaxLayers}"),
            [.. layers.Select(static layer => $"{layer.Name} ×")]);
    }

    /// <summary>The warning shown when a composition is full.</summary>
    public static string CompositionFull =>
        string.Create(CultureInfo.InvariantCulture, $"Composition supports at most {Composition.MaxLayers} layers.");

    /// <summary>Adds or removes emotes on the server and reloads its catalog.</summary>
    /// <param name="emotes">The server's emotes, or <see langword="null"/> before they load.</param>
    /// <param name="action">Add or remove.</param>
    /// <param name="emoteIds">The 7TV IDs.</param>
    /// <returns>Whether a request was sent, and the confirmation to show.</returns>
    /// <exception cref="ApiException">Botge refused the change or could not be reached.</exception>
    public static async Task<EmoteChangeResult> ApplyIdsAsync(EmotesModel? emotes, EmoteAction action, IReadOnlyList<string> emoteIds)
    {
        ArgumentNullException.ThrowIfNull(emoteIds);
        if (emotes is null || emoteIds.Count == 0)
        {
            return new EmoteChangeResult(Applied: false, Status: null);
        }

        await emotes.ApplyAsync(action, emoteIds).ConfigureAwait(true);
        return new EmoteChangeResult(Applied: true, string.IsNullOrEmpty(emotes.Status) ? null : emotes.Status);
    }

    /// <summary>Cancels the pending search and discovery request.</summary>
    public void Dispose()
    {
        CancelSearch();
        CancelDiscovery();
    }

    private (int RequestId, CancellationToken Token) BeginDiscoveryRequest(CancellationToken externalToken = default)
    {
        CancelDiscovery();
        _discovery = externalToken.CanBeCanceled
            ? CancellationTokenSource.CreateLinkedTokenSource(externalToken)
            : new CancellationTokenSource();
        IsLoadingPage = true;
        LoadingPageChanged?.Invoke(this, EventArgs.Empty);
        return (_activeDiscoveryRequestId, _discovery.Token);
    }

    private void EndDiscoveryRequest(int requestId)
    {
        if (requestId != _activeDiscoveryRequestId)
        {
            return;
        }

        IsLoadingPage = false;
        LoadingPageChanged?.Invoke(this, EventArgs.Empty);
    }
}
