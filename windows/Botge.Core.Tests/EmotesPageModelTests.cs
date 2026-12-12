using System.Net;
using System.Net.Http;
using System.Text;
using Xunit;

namespace Botge.Core.Tests;

public sealed class EmotesPageModelTests
{
    [Fact]
    public void SourcesParseAndSwitchingStartsANewGeneration()
    {
        Assert.Equal(EmoteListSource.Added, EmotesPageModel.ParseSource("Added"));
        Assert.Equal(EmoteListSource.Trending, EmotesPageModel.ParseSource("Trending"));
        Assert.Equal(EmoteListSource.Top, EmotesPageModel.ParseSource("Top"));
        Assert.Equal(EmoteListSource.Server, EmotesPageModel.ParseSource("Server"));
        Assert.Equal(EmoteListSource.Server, EmotesPageModel.ParseSource(null));

        using var page = new EmotesPageModel();
        Assert.False(page.IsDiscoverySource);
        Assert.Null(page.SelectSource(EmoteListSource.Server));
        var search = page.RestartSearch();
        var generation = page.SelectSource(EmoteListSource.Top);
        Assert.Equal(1, generation);
        Assert.True(search.IsCancellationRequested);
        Assert.True(page.IsDiscoverySource);
        Assert.Equal(DiscoveryMode.Top, page.ActiveDiscoveryMode);
        Assert.True(page.IsCurrentSource(1));
        _ = page.SelectSource(EmoteListSource.Trending);
        Assert.Equal(DiscoveryMode.Trending, page.ActiveDiscoveryMode);
        Assert.False(page.IsCurrentSource(1));

        var guild = page.BeginGuild();
        Assert.Equal(1, guild);
        Assert.True(page.IsCurrent(2, 1));
        Assert.False(page.IsCurrent(2, 0));
        Assert.False(page.IsCurrent(1, 1));
    }

    [Fact]
    public void FiltersFollowThePageControlsAndTheAddedList()
    {
        using var page = new EmotesPageModel();
        var filter = new EmoteFilter();
        page.ApplyFilters(filter, "cat", "meme", MotionFilter.Animated, OverlayFilter.Overlaying);
        Assert.Equal("cat", filter.Query);
        Assert.Equal("meme", filter.Tags);
        Assert.Equal(MotionFilter.Animated, filter.Motion);
        Assert.Equal(OverlayFilter.Overlaying, filter.Overlay);
        Assert.False(filter.ShowsOnlyAdded);

        _ = page.SelectSource(EmoteListSource.Added);
        page.ApplyFilters(filter, "", "", MotionFilter.Any, OverlayFilter.Any);
        Assert.Equal(MotionFilter.Any, filter.Motion);
        Assert.Equal(OverlayFilter.Any, filter.Overlay);
        Assert.True(filter.ShowsOnlyAdded);
    }

    [Fact]
    public async Task SearchesWaitOutTheDebounceUnlessReplaced()
    {
        using var page = new EmotesPageModel();
        var first = page.RestartSearch();
        var second = page.RestartSearch();
        Assert.True(first.IsCancellationRequested);
        Assert.False(await page.DebounceAsync(first));
        Assert.True(await page.DebounceAsync(second));
        page.CancelSearch();
        Assert.True(second.IsCancellationRequested);
        Assert.Equal(TimeSpan.FromMilliseconds(350), EmotesPageModel.SearchDebounce);
    }

    [Fact]
    public void LoadsAreCountedAndReported()
    {
        using var page = new EmotesPageModel();
        var changes = 0;
        page.LoadingChanged += (_, _) => changes++;
        page.BeginLoading();
        page.BeginLoading();
        Assert.True(page.IsLoading);
        page.EndLoading();
        Assert.True(page.IsLoading);
        page.EndLoading();
        page.EndLoading();
        Assert.False(page.IsLoading);
        Assert.Equal(5, changes);
    }

    [Fact]
    public void ScrollingAndFillingDecideWhenTheNextPageLoads()
    {
        using var page = new EmotesPageModel();
        Assert.False(page.ShouldLoadOnScroll(0, 0, hasMore: true));
        _ = page.SelectSource(EmoteListSource.Trending);
        Assert.False(page.ShouldLoadOnScroll(0, 0, hasMore: false));
        Assert.True(page.ShouldLoadOnScroll(40, 0, hasMore: true));
        Assert.False(page.ShouldLoadOnScroll(1000, 0, hasMore: true));
        Assert.True(page.ShouldLoadOnScroll(1000, 680, hasMore: true));

        Assert.False(page.ShouldFill(0, 0, hasMore: false));
        for (var burst = 1; burst <= EmotesPageModel.MaxAutoFillBurst; burst++)
        {
            Assert.True(page.ShouldFill(0, 0, hasMore: true));
            Assert.Equal(burst, page.AutoFillBurst);
        }

        Assert.False(page.ShouldFill(0, 0, hasMore: true));
        page.ResetFill();
        Assert.True(page.ShouldFill(1000, 700, hasMore: true));
        Assert.False(page.ShouldFill(1000, 0, hasMore: true));
        Assert.Equal(0, page.AutoFillBurst);

        _ = page.ShouldFill(0, 0, hasMore: true);
        _ = page.ShouldLoadOnScroll(1000, 0, hasMore: true);
        Assert.Equal(0, page.AutoFillBurst);
    }

    [Fact]
    public void SelectionsChooseDistinctIdsAndDriveTheBar()
    {
        CatalogEmote[] selected =
        [
            Emote("a", isAdded: false),
            Emote("a", isAdded: false),
            Emote("b", isAdded: true),
            Emote(null, isAdded: false),
        ];
        Assert.Equal(["a"], EmotesPageModel.Chosen(selected, isAdded: false));
        Assert.Equal(["b"], EmotesPageModel.Chosen(selected, isAdded: true));
        var many = Enumerable.Range(0, 20).Select(index => Emote(index.ToString(), isAdded: false));
        Assert.Equal(BotgeApi.MaxBatch, EmotesPageModel.Chosen(many, isAdded: false).Length);

        using var page = new EmotesPageModel();
        Assert.Equal(
            new SelectionBarState(false, false, "", true, false, false),
            page.SelectionBar(canManage: false, selecting: true, selected));
        Assert.Equal(
            new SelectionBarState(true, false, "", true, false, false),
            page.SelectionBar(canManage: true, selecting: false, selected));
        Assert.Equal(
            new SelectionBarState(true, true, "4 selected", true, true, true),
            page.SelectionBar(canManage: true, selecting: true, selected));
        _ = page.SelectSource(EmoteListSource.Added);
        var added = page.SelectionBar(canManage: true, selecting: true, [Emote("b", isAdded: true)]);
        Assert.True(added.SelectToggleVisible);
        Assert.True(added.BarVisible);
        Assert.Equal("1 selected", added.CountText);
        Assert.False(added.AddVisible);
        Assert.False(added.AddEnabled);
        Assert.True(added.RemoveEnabled);
    }

    [Fact]
    public void TheComposeBarListsLayersAndHidesWhenEmpty()
    {
        var composition = new Composition();
        var empty = EmotesPageModel.ComposeBar(composition);
        Assert.False(empty.Visible);
        Assert.Equal("0 / 32", empty.CountText);
        Assert.Empty(empty.Labels);

        Assert.True(composition.Add(Emote("a", isAdded: false) with { Name = "Cat", ComposeToken = "Cat" }));
        var bar = EmotesPageModel.ComposeBar(composition);
        Assert.True(bar.Visible);
        Assert.Equal("1 / 32", bar.CountText);
        Assert.Equal(["Cat ×"], bar.Labels);
        Assert.Equal("Composition supports at most 32 layers.", EmotesPageModel.CompositionFull);
    }

    [Fact]
    public void UnshownDiscoveryContinuesAfterTheShownEmotes()
    {
        CatalogEmote[] visible = [Emote("a", false), Emote("b", false), Emote("c", false)];
        Assert.Equal(["b", "c"], EmotesPageModel.Unshown(visible, 1).Select(static emote => emote.SevenTvId));
        Assert.Empty(EmotesPageModel.Unshown(visible, 3));
        Assert.False(new EmotesPageModel().ShowsDiscoveryFooter(1));
    }

    [Fact]
    public async Task AddingAndRemovingSendsOneBatchAndReportsTheResult()
    {
        Assert.False((await EmotesPageModel.ApplyIdsAsync(null, EmoteAction.Add, ["a"])).Applied);

        var handler = new ScriptedHandler();
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        using var discoveryHttp = new HttpClient(new ScriptedHandler());
        var emotes = new EmotesModel(api, new SevenTvDiscovery(discoveryHttp), "1");
        Assert.False((await EmotesPageModel.ApplyIdsAsync(emotes, EmoteAction.Add, [])).Applied);
        Assert.Empty(handler.Requests);

        handler.Enqueue(200, """[{"emoteId":"a","ok":true,"message":"added"}]""");
        handler.Enqueue(200, Catalog);
        var change = await EmotesPageModel.ApplyIdsAsync(emotes, EmoteAction.Add, ["a"]);
        Assert.True(change.Applied);
        Assert.Equal("added", change.Status);

        handler.Enqueue(200, "[]");
        handler.Enqueue(200, Catalog);
        Assert.Equal(new EmoteChangeResult(true, null), await EmotesPageModel.ApplyIdsAsync(emotes, EmoteAction.Remove, ["a"]));
    }

    [Fact]
    public async Task RankingsLoadOnlyForDiscoveryListsAndUseTheCache()
    {
        var (handler, emotes, scope, http) = Discovery();
        using var scopeLease = scope;
        using var httpLease = http;
        using var page = new EmotesPageModel();
        Assert.Equal(DiscoveryLoadOutcome.Skipped, await page.LoadRankingAsync(null));
        Assert.Equal(DiscoveryLoadOutcome.Skipped, await page.LoadRankingAsync(emotes));

        _ = page.SelectSource(EmoteListSource.Trending);
        var footer = new List<bool>();
        page.LoadingPageChanged += (_, _) => footer.Add(page.IsLoadingPage);
        handler.Enqueue(200, Page("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        Assert.Equal(DiscoveryLoadOutcome.Loaded, await page.LoadRankingAsync(emotes));
        Assert.Equal([true, false], footer);
        Assert.False(page.IsLoadingPage);
        Assert.Equal(DiscoveryLoadOutcome.Cached, await page.LoadRankingAsync(emotes));

        handler.Enqueue(200, Page("bbbbbbbbbbbbbbbbbbbbbbbbbb"));
        Assert.Equal(DiscoveryLoadOutcome.Loaded, await page.LoadRankingAsync(emotes, forceRefresh: true));

        using var cancelled = new CancellationTokenSource();
        await cancelled.CancelAsync();
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() =>
            page.LoadRankingAsync(emotes, forceRefresh: true, cancelled.Token));
        Assert.False(page.IsLoadingPage);
    }

    [Fact]
    public async Task ARankingOvertakenByAServerSwitchIsSuperseded()
    {
        var gate = new GatedHandler();
        var (_, emotes, scope, http) = Discovery(gate);
        using var scopeLease = scope;
        using var httpLease = http;
        using var page = new EmotesPageModel();
        _ = page.SelectSource(EmoteListSource.Top);
        var load = page.LoadRankingAsync(emotes);
        await gate.Started;
        _ = page.BeginGuild();
        gate.Release(Page("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        var outcome = await load.ContinueWith(static task => task.IsCanceled ? DiscoveryLoadOutcome.Superseded : task.Result);
        Assert.Equal(DiscoveryLoadOutcome.Superseded, outcome);
        Assert.False(page.IsLoadingPage);
    }

    [Fact]
    public async Task NextPagesAppendUntilThereAreNoMore()
    {
        var (handler, emotes, scope, http) = Discovery();
        using var scopeLease = scope;
        using var httpLease = http;
        using var page = new EmotesPageModel();
        Assert.Equal(DiscoveryLoadOutcome.Skipped, (await page.LoadNextPageAsync(null)).Outcome);
        _ = page.SelectSource(EmoteListSource.Trending);
        Assert.Equal(DiscoveryLoadOutcome.Skipped, (await page.LoadNextPageAsync(emotes)).Outcome);

        handler.Enqueue(200, Page("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        _ = await page.LoadRankingAsync(emotes);
        Assert.True(emotes.HasMoreDiscovery);
        handler.Enqueue(200, Page("bbbbbbbbbbbbbbbbbbbbbbbbbb"));
        var next = await page.LoadNextPageAsync(emotes);
        Assert.Equal(DiscoveryLoadOutcome.Loaded, next.Outcome);
        Assert.Null(next.Error);
        Assert.True(next.FillAgain);
        Assert.Equal(2, emotes.DiscoveryPage);
        Assert.False(page.IsLoading);
        Assert.Equal(DiscoveryLoadOutcome.Skipped, (await page.LoadNextPageAsync(emotes)).Outcome);
    }

    [Fact]
    public async Task NextPageFailuresAreReportedOnlyWhileCurrent()
    {
        var gate = new GatedHandler();
        var (_, emotes, scope, http) = Discovery(gate);
        using var scopeLease = scope;
        using var httpLease = http;
        using var page = new EmotesPageModel();
        _ = page.SelectSource(EmoteListSource.Trending);
        var first = page.LoadRankingAsync(emotes);
        await gate.Started;
        gate.Release(Page("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        _ = await first;

        gate.Reset();
        var failed = page.LoadNextPageAsync(emotes);
        await gate.Started;
        Assert.True(page.IsLoadingPage);
        Assert.Equal(DiscoveryLoadOutcome.Skipped, (await page.LoadNextPageAsync(emotes)).Outcome);
        gate.Release("not json");
        var load = await failed;
        Assert.Equal(DiscoveryLoadOutcome.Failed, load.Outcome);
        Assert.False(string.IsNullOrEmpty(load.Error));
        Assert.False(load.FillAgain);

        gate.Reset();
        var stale = page.LoadNextPageAsync(emotes);
        await gate.Started;
        _ = page.BeginGuild();
        gate.Release("not json");
        Assert.Equal(DiscoveryLoadOutcome.Superseded, (await stale).Outcome);

        gate.Reset();
        _ = page.SelectSource(EmoteListSource.Top);
        _ = page.SelectSource(EmoteListSource.Trending);
        Assert.True(emotes.HasMoreDiscovery);
        var cancelled = page.LoadNextPageAsync(emotes);
        await gate.Started;
        page.CancelDiscovery();
        gate.Release(Page("bbbbbbbbbbbbbbbbbbbbbbbbbb"));
        Assert.Equal(DiscoveryLoadOutcome.Superseded, (await cancelled).Outcome);
        Assert.False(page.IsLoading);
    }

    [Fact]
    public async Task ReloadCancelsTheDiscoveryRequestInFlight()
    {
        var gate = new GatedHandler();
        var (_, emotes, scope, http) = Discovery(gate);
        using var scopeLease = scope;
        using var httpLease = http;
        using var page = new EmotesPageModel();
        _ = page.SelectSource(EmoteListSource.Trending);
        var load = page.LoadRankingAsync(emotes);
        await gate.Started;
        Assert.True(page.IsLoadingPage);
        Assert.True(page.ShowsDiscoveryFooter(1));
        Assert.False(page.ShowsDiscoveryFooter(0));
        page.BeginReload();
        Assert.False(page.IsLoadingPage);
        gate.Release(Page("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => load);
    }

    private const string Catalog = """{"emotes":[],"canManageEmotes":true,"canComposeDiscovery":false}""";

    private static (ScriptedHandler Api, EmotesModel Emotes, ApiClientScope Scope, HttpClient Http) Discovery(
        HttpMessageHandler? discoveryHandler = null)
    {
        var handler = new ScriptedHandler();
        var scope = WatchTests.ApiTestsClient(handler);
        var http = new HttpClient(discoveryHandler ?? handler);
        return (handler, new EmotesModel(scope.Api, new SevenTvDiscovery(http), "1"), scope, http);
    }

    private static CatalogEmote Emote(string? sevenTvId, bool isAdded) => new()
    {
        Name = sevenTvId ?? "none",
        Source = EmoteSource.SevenTv,
        Image = "/emotes/" + (sevenTvId ?? "none"),
        IsAnimated = false,
        IsAdded = isAdded,
        SevenTvId = sevenTvId,
    };

    private static string Page(string id) =>
        "{\"data\":{\"emotes\":{\"search\":{\"pageCount\":2,\"items\":["
        + "{\"id\":\"" + id + "\",\"defaultName\":\"Cat\",\"tags\":[],\"flags\":"
        + """{"animated":false,"nsfw":false,"private":false,"publicListed":true,"defaultZeroWidth":false}"""
        + ",\"images\":[{\"url\":\"https://cdn.7tv.app/emote/" + id + "/2x.webp\"}]}]}}}}";

    private sealed class GatedHandler : HttpMessageHandler
    {
        private TaskCompletionSource _started = new(TaskCreationOptions.RunContinuationsAsynchronously);
        private TaskCompletionSource<string> _body = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public Task Started => _started.Task;

        public void Release(string body) => _body.TrySetResult(body);

        public void Reset()
        {
            _started = new(TaskCreationOptions.RunContinuationsAsynchronously);
            _body = new(TaskCreationOptions.RunContinuationsAsynchronously);
        }

        protected override async Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken)
        {
            var body = _body;
            _ = _started.TrySetResult();
            var text = await body.Task.ConfigureAwait(false);
            return new HttpResponseMessage(HttpStatusCode.OK)
            {
                Content = new StringContent(text, Encoding.UTF8, "application/json"),
            };
        }
    }
}
