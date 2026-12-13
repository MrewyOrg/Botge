using System.Net;
using System.Text;
using Xunit;

namespace Botge.Core.Tests;

public sealed class CatalogHistoryTests
{
    [Fact]
    public async Task HistoryPreviewAndRestoreRoundTrip()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """
            {"currentRevision":3,"revisions":[{"revision":1,"recordedAt":100,"actorId":"42","edit":{"type":"baseline"}}]}
            """);
        handler.Enqueue(200, """
            {"currentRevision":3,"targetRevision":1,"added":["Wave"],"removed":[],"updated":[],"orderChanged":false,
            "currentSettings":{"allowEveryone":false,"allowedRoles":[]},
            "restoredSettings":{"allowEveryone":true,"allowedRoles":["9"]}}
            """);
        handler.Enqueue(200, """{"currentRevision":4}""");
        handler.Enqueue(200, """{"currentRevision":4,"revisions":[]}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var history = new CatalogHistoryModel(api, "1");
        await history.LoadAsync();
        Assert.Equal(3ul, history.History!.CurrentRevision);
        var entry = history.History.Revisions[0];
        Assert.Equal(1ul, entry.Revision);
        Assert.Equal(100ul, entry.RecordedAt);
        Assert.Equal("42", entry.ActorId);
        Assert.Equal("baseline", entry.Edit.Type);
        Assert.Null(entry.Edit.Revision);
        Assert.Null(entry.Edit.Name);
        await history.RestoreAsync();
        Assert.Null(history.Preview);
        await history.OpenAsync(1);
        Assert.True(history.Preview!.HasChanges);
        Assert.Equal("Wave", history.Preview.Added[0]);
        await history.RestoreAsync();
        Assert.Contains("4", history.Notice, StringComparison.Ordinal);
        Assert.Equal(4ul, history.History!.CurrentRevision);
    }

    [Fact]
    public async Task ALateDiscoveryPageDoesNotReplaceTheNewerRanking()
    {
        var gate = new DiscoveryGate();
        using var client = WatchTests.ApiTestsClient(new ScriptedHandler());
        var (api, _) = client;
        using var discoveryHttp = new HttpClient(gate);
        var emotes = new EmotesModel(api, new SevenTvDiscovery(discoveryHttp), "1");
        var late = emotes.LoadDiscoveryAsync(DiscoveryMode.Top, 2);
        await gate.FirstEntered;
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1);
        gate.Release();
        await late;
        Assert.Equal(DiscoveryMode.Trending, emotes.Discovery);
        Assert.Equal(1, emotes.DiscoveryPage);
        _ = Assert.Single(emotes.Trending);
    }

    [Fact]
    public void PreviewWithoutDifferencesHasNoChanges()
    {
        var same = new EmotePolicy { AllowsEveryone = true, AllowedRoleIds = ["1"] };
        var preview = new CatalogPreview
        {
            CurrentRevision = 2,
            TargetRevision = 2,
            CurrentSettings = same,
            RestoredSettings = same,
        };
        Assert.False(preview.HasChanges);
    }

    [Fact]
    public void AppLockAsksOnLaunchAndAfterTheGracePeriod()
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        Assert.False(AppLockPolicy.RequiresUnlock(false, AppLockTimeout.Immediately, null, now));
        Assert.True(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.OneHour, null, now));
        Assert.False(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.OneMinute, now.AddSeconds(-30), now));
        Assert.True(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.OneMinute, now.AddMinutes(-1), now));
        Assert.True(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.Immediately, now, now));
        Assert.True(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.FifteenMinutes, now.AddMinutes(-15), now));
        Assert.False(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.OneHour, now.AddMinutes(-30), now));
    }

    [Fact]
    public void GuessNoticeHidesThePlaceWhenTheAppIsLocked()
    {
        var playing = new GameState
        {
            Phase = GamePhase.Round,
            Round = 1,
            Rounds = 3,
            Hint = "c_",
            Players = [new GameScore("me", 2), new GameScore("them", 1)],
        };
        Assert.Equal("Round 1/3 c_  #1", GuessNotice.Text(playing, "me", isPrivate: false));
        Assert.Equal("Round 1/3 c_", GuessNotice.Text(playing, "me", isPrivate: true));
        Assert.Equal("Round 1/3 c_", GuessNotice.Text(playing, "missing", isPrivate: false));
        Assert.Null(GuessNotice.Text(playing with { Phase = GamePhase.Lobby }, "me", isPrivate: false));
    }

    private sealed class DiscoveryGate : HttpMessageHandler
    {
        private readonly TaskCompletionSource _firstEntered = new(TaskCreationOptions.RunContinuationsAsynchronously);
        private readonly TaskCompletionSource _gate = new(TaskCreationOptions.RunContinuationsAsynchronously);
        private int _calls;

        public Task FirstEntered => _firstEntered.Task;

        public void Release() => _gate.TrySetResult();

        protected override async Task<HttpResponseMessage> SendAsync(
            HttpRequestMessage request,
            CancellationToken cancellationToken)
        {
            var call = Interlocked.Increment(ref _calls);
            if (call == 1)
            {
                _ = _firstEntered.TrySetResult();
                await _gate.Task.WaitAsync(cancellationToken);
            }

            var id = call == 1 ? "bbbbbbbbbbbbbbbbbbbbbbbbbb" : "aaaaaaaaaaaaaaaaaaaaaaaaaa";
            var body = "{\"data\":{\"emotes\":{\"search\":{\"pageCount\":1,\"items\":[{\"id\":\""
                + id
                + "\",\"defaultName\":\"Cat\",\"flags\":{\"animated\":false,\"nsfw\":false,\"private\":false,\"publicListed\":true},\"images\":[{\"url\":\"https://cdn.7tv.app/emote/"
                + id
                + "/2x.webp\"}]}]}}}}";
            return new HttpResponseMessage(HttpStatusCode.OK)
            {
                Content = new StringContent(body, Encoding.UTF8, "application/json"),
            };
        }
    }
}
