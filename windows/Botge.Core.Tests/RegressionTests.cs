using System.Net;
using System.Net.Sockets;
using System.Net.WebSockets;
using System.Runtime.CompilerServices;
using System.Text;
using Xunit;

namespace Botge.Core.Tests;

public sealed class RegressionTests
{
    [Fact]
    public async Task WatchReconnectsOnWebSocketExceptionAndIgnoresMissingType()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"ticket":"t1"}""");
        handler.Enqueue(200, """{"ticket":"t2"}""");
        handler.Enqueue(200, """{"ticket":"t3"}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var socket = new FlakyConnector();
        var pauses = 0;
        var watch = new CatalogWatch(api, socket, (_, _) =>
        {
            pauses++;
            return pauses < 3 ? Task.CompletedTask : throw new OperationCanceledException();
        });
        await watch.RunAsync("1", () => Task.CompletedTask, CancellationToken.None);
        Assert.Equal(3, pauses);
    }

    [Fact]
    public async Task GuessModelHandlesDisconnectStaleSocketAndDispose()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"ticket":"t1","userId":"me"}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var sockets = new DisconnectingConnector();
        var disconnected = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        await using var guess = new GuessModel(api, sockets, "1");
        guess.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(GuessModel.Notice) && guess.Notice == "The room connection closed.")
            {
                _ = disconnected.TrySetResult();
            }
        };

        await guess.JoinAsync(GameRoomCode.Parse("ABC234")!);
        await disconnected.Task.WaitAsync(TimeSpan.FromSeconds(5));
        Assert.Null(guess.Room);
        Assert.Null(guess.State);
        Assert.False(guess.NeedsLeaveConfirmation);

        // Overlong drafts without a hint are not sent over the socket.
        handler.Enqueue(200, """{"ticket":"t2","userId":"me"}""");
        var openSockets = new FakeConnector(holdOpen: true);
        openSockets.Enqueue(["""{"type":"state","state":{"phase":"lobby","round":0,"rounds":0,"roundMs":0,"players":[]}}"""]);
        await using var openGuess = new GuessModel(api, openSockets, "1");
        await openGuess.JoinAsync(GameRoomCode.Parse("ABC234")!);
        openGuess.Draft = new string('a', GameCommand.MaxGuessBytes + 1);
        await openGuess.SubmitAsync();
        Assert.DoesNotContain(openSockets.Sent, static text => text.Contains("\"guess\"", StringComparison.Ordinal));
        await openGuess.LeaveAsync();

        // IOException / ObjectDisposedException / clean EOF also close cleanly.
        foreach (var ex in new Exception?[] { new IOException("eof"), new ObjectDisposedException("socket"), null })
        {
            handler.Enqueue(200, """{"ticket":"t3","userId":"me"}""");
            var errSockets = new ErrorOnReceiveConnector(ex);
            var closed = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
            await using var failing = new GuessModel(api, errSockets, "1");
            failing.PropertyChanged += (_, args) =>
            {
                if (args.PropertyName == nameof(GuessModel.Notice) && failing.Notice is not null)
                {
                    _ = closed.TrySetResult();
                }
            };
            await failing.JoinAsync(GameRoomCode.Parse("ABC234")!);
            await closed.Task.WaitAsync(TimeSpan.FromSeconds(5));
            Assert.Equal("The room connection closed.", failing.Notice);
        }
    }

    [Fact]
    public async Task AuthSessionHandles429WaiterCancelAndConcurrent401()
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        Assert.Equal(LoginFailure.Network, Assert.Throws<LoginException>(() =>
            DiscordOAuth.Tokens(429, "{}", now)).Failure);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() =>
            DiscordOAuth.Tokens(200, """{"token_type":123}""", now)).Failure);

        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        Assert.Equal("abc", oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/CALLBACK?code=abc&state=s"), "s"));

        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes("{}"));
        using (var corrupt = new AuthSession(oauth, new HttpClient(new ScriptedHandler()), store))
        {
            Assert.False(corrupt.IsSignedIn);
        }

        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"old","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var holding = new SlowTokenHandler();
        using var session = new AuthSession(oauth, new HttpClient(holding), store, new FixedClock(now));

        using var cts1 = new CancellationTokenSource();
        var renew1 = session.RenewAsync("old", cts1.Token);
        await holding.Started.WaitAsync(TimeSpan.FromSeconds(5));
        var renew2 = session.RenewAsync("old", CancellationToken.None);
        await cts1.CancelAsync();
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => renew1);
        holding.Release("""{"access_token":"fresh","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        var result = await renew2;
        Assert.Equal("fresh", result.AccessToken);

        // Concurrent caller with stale failed token reuses the fresh token without another refresh.
        var reused = await session.RenewAsync("old", CancellationToken.None);
        Assert.Equal("fresh", reused.AccessToken);
        Assert.Equal(1, holding.Calls);
    }

    [Fact]
    public void DiscoveryFailsClosedAndHandlesMalformedJsonAndRunes()
    {
        const string missingFlags = """
        {"data":{"emotes":{"search":{"pageCount":1,"items":[
          {"id":"aaaaaaaaaaaaaaaaaaaaaaaaaa","defaultName":"MissingNsfw","flags":{"private":false,"publicListed":true,"animated":false},"images":[{"url":"https://cdn.7tv.app/emote/aaaaaaaaaaaaaaaaaaaaaaaaaa/2x.webp"}]},
          {"id":"bbbbbbbbbbbbbbbbbbbbbbbbbb","defaultName":"MissingAnimated","flags":{"nsfw":false,"private":false,"publicListed":true},"images":[{"url":"https://cdn.7tv.app/emote/bbbbbbbbbbbbbbbbbbbbbbbbbb/2x.webp"}]}
        ]}}}}
        """;
        var empty = SevenTvDiscovery.Parse(missingFlags);
        Assert.Empty(empty.Emotes);

        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("[]")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("[]")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"state"}""")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"state","state":{"phase":"round","round":-1,"rounds":1,"roundMs":100}}""")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"error","message":123}""")).Failure);
        Assert.Null(GameMessage.Parse("""{"type":"future_event"}"""));
    }

    [Fact]
    public async Task ModelsAndConfigAndImagesEnforceInvariants()
    {
        var filter = new EmoteFilter { Tags = "Funny, CAT" };
        Assert.Equal(["funny", "cat"], filter.TagTerms);

        Assert.Equal(
            ConfigurationFailure.InvalidRedirectPort,
            Assert.Throws<ConfigurationException>(() => AppConfiguration.Parse(
                "https://botge.example.com/app/v1", "12345678901234567", false, "+4317")).Failure);

        var directory = Directory.CreateTempSubdirectory("botge-cfg-");
        try
        {
            var cfgFile = Path.Join(directory.FullName, LocalConfiguration.FileName);
            File.WriteAllText(cfgFile, "[]");
            Assert.Equal(
                ConfigurationFailure.InvalidApiBaseUrl,
                Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false)).Failure);

            // Unreadable or locked config files map to InvalidApiBaseUrl.
            if (!OperatingSystem.IsWindows())
            {
                File.SetUnixFileMode(cfgFile, UnixFileMode.None);
                try
                {
                    Assert.Equal(
                        ConfigurationFailure.InvalidApiBaseUrl,
                        Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false)).Failure);
                }
                finally
                {
                    File.SetUnixFileMode(cfgFile, UnixFileMode.UserRead | UnixFileMode.UserWrite);
                }
            }
            else
            {
                using var locked = new FileStream(cfgFile, FileMode.Open, FileAccess.ReadWrite, FileShare.None);
                Assert.Equal(
                    ConfigurationFailure.InvalidApiBaseUrl,
                    Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false)).Failure);
            }
        }
        finally
        {
            directory.Delete(recursive: true);
        }

        using var busy = new TcpListener(IPAddress.Loopback, 0);
        busy.Start();
        var busyPort = ((IPEndPoint)busy.LocalEndpoint).Port;
        using var busySession = new AuthSession(
            new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:1/callback")),
            new HttpClient(new ScriptedHandler()),
            new MemorySecretStore());
        var listenerFail = await Assert.ThrowsAsync<LoginException>(() =>
            LoginCoordinator.SignInAsync(busySession, "12345678901234567", busyPort, new DummyBrowser()));
        Assert.Equal(LoginFailure.Network, listenerFail.Failure);

        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn/"));
        Assert.Null(EmoteImages.RequestUrl("/7tv-cdn/bad host/x.png"));

        var now = DateTimeOffset.Parse("2026-01-01T00:05:00Z");
        Assert.True(AppLockPolicy.RequiresUnlock(true, AppLockTimeout.OneHour, now.AddMinutes(1), now));

        var loading = new GameState { Phase = GamePhase.Loading, Round = 0, Rounds = 3 };
        Assert.Null(GuessNotice.Text(loading, "me", isPrivate: false));
        var reveal = new GameState { Phase = GamePhase.Reveal, Round = 1, Rounds = 3, Hint = null };
        Assert.Equal("Reveal 1/3", GuessNotice.Text(reveal, "me", isPrivate: true));

        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"guilds":[{"id":"2","name":"Second","administrator":false}]}""");
        handler.Enqueue(200, """{"color":"#112233"}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var shell = new ShellModel(api);
        shell.SelectGuild("gone");
        await shell.LoadAsync();
        Assert.Equal("2", shell.GuildId);

        var memberSettings = new ServerSettingsModel(api, "2", isAdministrator: false);
        await memberSettings.LoadAsync();
        Assert.False(memberSettings.IsDirty);
        memberSettings.EditPolicy(new EmotePolicy { AllowedRoleIds = ["r1"] });
        Assert.False(memberSettings.IsDirty);
        shell.Clear();
        Assert.Empty(shell.Guilds);
        Assert.Null(shell.GuildId);
    }

    [Fact]
    public async Task EqualRoleListsDoNotMarkAdminSettingsDirty()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"voice":{"channelId":null,"statusEnabled":false},"channels":[]}""");
        handler.Enqueue(200, """{"sevenTvSet":null,"allowEveryone":false,"allowedRoles":["r1","r2"],"roles":[{"id":"r1","name":"Mod"},{"id":"r2","name":"Admin"}]}""");
        handler.Enqueue(200, """{"color":""}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var settings = new ServerSettingsModel(api, "1", isAdministrator: true);
        await settings.LoadAsync();
        settings.EditVoice(new VoiceSettings { ChannelId = "", Status = "   ", IsStatusEnabled = false });
        settings.EditPolicy(settings.Policy with { SevenTvSet = " ", AllowedRoleIds = ["r2", "r1"] });
        Assert.False(settings.IsDirty);

        Assert.Equal("", GameState.FormatHintSlots(null));
        Assert.Equal("", GameState.FormatHintSlots("   "));
        Assert.Equal("_ _ a _ _", GameState.FormatHintSlots("__a__"));
    }

    [Fact]
    public async Task ApiTimeoutMapsToNetworkAndEmptyErrorUsesStatusMessage()
    {
        var timeout = new TimeoutHandler();
        var store = new MemorySecretStore();
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var sessionHttp = new HttpClient(new ScriptedHandler());
        using var session = new AuthSession(oauth, sessionHttp, store, new FixedClock(now));
        using var timeoutHttp = new HttpClient(timeout);
        var api = new BotgeApi(new Uri("https://botge.example.com/app/v1/"), session, timeoutHttp);
        var network = await Assert.ThrowsAsync<ApiException>(() => api.GuildsAsync());
        Assert.Equal(ApiFailure.Network, network.Failure);

        var bodyless = new ScriptedHandler();
        bodyless.Enqueue(500, """{"message":""}""");
        using var client2 = WatchTests.ApiTestsClient(bodyless);
        var (api2, _) = client2;
        var error = await Assert.ThrowsAsync<ApiException>(() => api2.GuildsAsync());
        Assert.Equal("Unavailable", error.Message);
    }

    [Fact]
    public void AppConfigurationAcceptsLocalIpv6AndRejectsPublicIpv6()
    {
        Assert.Equal(
            Uri.UriSchemeHttp,
            AppConfiguration.Parse("http://[fe80::1]/app/v1", "12345678901234567", allowsLocalHttp: true).ApiBaseUrl.Scheme);
        Assert.Equal(
            Uri.UriSchemeHttp,
            AppConfiguration.Parse("http://[fd12::1]/app/v1", "12345678901234567", allowsLocalHttp: true).ApiBaseUrl.Scheme);
        Assert.Equal(
            ConfigurationFailure.InvalidApiBaseUrl,
            Assert.Throws<ConfigurationException>(() =>
                AppConfiguration.Parse("http://[2001:4860:4860::8888]/app/v1", "12345678901234567", allowsLocalHttp: true)).Failure);
    }

    [Fact]
    public async Task ProtocolCallbackBrokerCleansUpRegistrationsAndBoundedHttpRejectsOversizeBodies()
    {
        var broker = new ProtocolCallbackBroker();
        using var deliveredCts = new CancellationTokenSource();
        var waitDelivered = broker.WaitAsync("state-ok", deliveredCts.Token);
        Assert.True(broker.TryDeliver(new Uri("discord-1:/authorize/callback?code=abc&state=state-ok")));
        _ = await waitDelivered;
        await deliveredCts.CancelAsync();

        using var activeCts = new CancellationTokenSource();
        var waitCancelled = broker.WaitAsync("state-cancel", activeCts.Token);
        await activeCts.CancelAsync();
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => waitCancelled);
        Assert.False(broker.TryDeliver(new Uri("discord-1:/authorize/callback?code=abc&state=state-cancel")));

        using var replacedCts = new CancellationTokenSource();
        var waitReplaced = broker.WaitAsync("state-old", replacedCts.Token);
        var waitNew = broker.WaitAsync("state-new", CancellationToken.None);
        _ = await Assert.ThrowsAnyAsync<OperationCanceledException>(() => waitReplaced);
        await replacedCts.CancelAsync();
        Assert.True(broker.TryDeliver(new Uri("discord-1:/authorize/callback?code=xyz&state=state-new")));
        _ = await waitNew;

        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        var apiStore = new MemorySecretStore();
        apiStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var apiOauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var apiSessionHttp = new HttpClient(new ScriptedHandler());
        using var apiSession = new AuthSession(apiOauth, apiSessionHttp, apiStore, new FixedClock(now));

        using var oversizeHttp = new HttpClient(new OversizeHandler(withContentLength: true, size: (8 * 1024 * 1024) + 1));
        var oversizeApi = new BotgeApi(
            new Uri("https://botge.example.com/app/v1/"),
            apiSession,
            oversizeHttp);
        var headerError = await Assert.ThrowsAsync<ApiException>(() => oversizeApi.GuildsAsync());
        Assert.Equal(ApiFailure.Malformed, headerError.Failure);

        using var streamedHttp = new HttpClient(new OversizeHandler(withContentLength: false, size: (8 * 1024 * 1024) + 64));
        var streamedApi = new BotgeApi(
            new Uri("https://botge.example.com/app/v1/"),
            apiSession,
            streamedHttp);
        var streamError = await Assert.ThrowsAsync<ApiException>(() => streamedApi.GuildsAsync());
        Assert.Equal(ApiFailure.Malformed, streamError.Failure);

        var discoveryHandler = new OversizeHandler(withContentLength: true, size: (8 * 1024 * 1024) + 1);
        using var discoveryHttp = new HttpClient(discoveryHandler);
        var discovery = new SevenTvDiscovery(discoveryHttp);
        var discoveryError = await Assert.ThrowsAsync<ApiException>(() =>
            discovery.PageAsync(DiscoveryMode.Top, 1, new EmoteFilter()));
        Assert.Equal(ApiFailure.Malformed, discoveryError.Failure);

        using var ioHttp = new HttpClient(new FaultingHandler(static () => new IOException("reset")));
        var ioDiscovery = new SevenTvDiscovery(ioHttp);
        Assert.Equal(ApiFailure.Network, (await Assert.ThrowsAsync<ApiException>(() =>
            ioDiscovery.PageAsync(DiscoveryMode.Top, 1, new EmoteFilter()))).Failure);

        using var timeoutDiscoveryHttp = new HttpClient(new TimeoutHandler());
        var timeoutDiscovery = new SevenTvDiscovery(timeoutDiscoveryHttp);
        Assert.Equal(ApiFailure.Network, (await Assert.ThrowsAsync<ApiException>(() =>
            timeoutDiscovery.PageAsync(DiscoveryMode.Top, 1, new EmoteFilter()))).Failure);

        var authHandler = new OversizeHandler(withContentLength: true, size: (1024 * 1024) + 1);
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var authHttp = new HttpClient(authHandler);
        using var authSession = new AuthSession(oauth, authHttp, new MemorySecretStore());
        var authError = await Assert.ThrowsAsync<LoginException>(() =>
            authSession.SignInAsync("code", Pkce.FromVerifier("verifier")));
        Assert.Equal(LoginFailure.Malformed, authError.Failure);
    }

    [Fact]
    public async Task AuthSessionDisposeAndGuessModelLeaveSurviveInFlightOperations()
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"old","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var holding = new SlowTokenHandler();
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var holdingHttp = new HttpClient(holding);
        using var session = new AuthSession(oauth, holdingHttp, store, new FixedClock(now));
        var renewal = session.RenewAsync("old", CancellationToken.None);
        await holding.Started.WaitAsync(TimeSpan.FromSeconds(5));
        session.Dispose();
        holding.Release("""{"access_token":"fresh","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        var renewed = await renewal;
        Assert.Equal("fresh", renewed.AccessToken);

        var apiHandler = new ScriptedHandler();
        apiHandler.Enqueue(200, """{"ticket":"t1","userId":"me"}""");
        using var apiClient = WatchTests.ApiTestsClient(apiHandler);
        var (api, _) = apiClient;
        var sockets = new FakeConnector(holdOpen: true);
        sockets.Enqueue(["""{"type":"state","state":{"phase":"lobby","round":0,"rounds":0,"roundMs":0,"players":[]}}"""]);
        await using var guess = new GuessModel(api, sockets, "1");
        await guess.JoinAsync(GameRoomCode.Parse("ABC234")!);
        await guess.LeaveAsync();
        await guess.LeaveAsync();
        Assert.Null(guess.Room);
        Assert.Null(guess.State);
    }

    [Fact]
    public async Task EmotesModelDiscoveryCachesEvictsDeduplicatesAndRespectsTtl()
    {
        const string idA = "aaaaaaaaaaaaaaaaaaaaaaaaaa";
        const string idB = "bbbbbbbbbbbbbbbbbbbbbbbbbb";
        const string idC = "cccccccccccccccccccccccccc";

        var clock = new FixedClock(DateTimeOffset.Parse("2026-01-01T00:00:00Z"));
        using var apiHandler = new ScriptedHandler();
        using var client = WatchTests.ApiTestsClient(apiHandler);
        var (api, _) = client;
        using var discoveryHandler = new ScriptedHandler();
        using var discoveryHttp = new HttpClient(discoveryHandler);
        var discovery = new SevenTvDiscovery(discoveryHttp);
        var emotes = new EmotesModel(api, discovery, "1", clock: clock);

        Assert.False(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));
        Assert.Empty(emotes.VisibleDiscovery);
        Assert.False(emotes.HasMoreDiscovery);

        discoveryHandler.Enqueue(200, DiscoveryJson(2, idA, idA, idB));
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1);
        Assert.Equal(2, emotes.VisibleDiscovery.Count);
        Assert.True(emotes.HasMoreDiscovery);
        Assert.Equal(1, emotes.DiscoveryPage);

        // Within TTL, page 1 hits the in-memory cache without sending a second HTTP request.
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1);
        _ = Assert.Single(discoveryHandler.Requests);

        // Switching mode and calling TryApplyCachedDiscovery restores Trending without HTTP.
        discoveryHandler.Enqueue(200, DiscoveryJson(1, idC));
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Top, 1);
        _ = Assert.Single(emotes.VisibleDiscovery);
        Assert.Equal(2, discoveryHandler.Requests.Count);
        Assert.True(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));
        Assert.Equal(2, emotes.VisibleDiscovery.Count);
        Assert.Equal(2, discoveryHandler.Requests.Count);

        // Page 2 appends and deduplicates against page 1.
        discoveryHandler.Enqueue(200, DiscoveryJson(2, idA, idC));
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 2);
        Assert.Equal(3, emotes.VisibleDiscovery.Count);
        Assert.False(emotes.HasMoreDiscovery);
        Assert.Equal(3, discoveryHandler.Requests.Count);

        // forceRefresh bypasses the cache even within TTL.
        discoveryHandler.Enqueue(200, DiscoveryJson(1, idB));
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1, forceRefresh: true);
        _ = Assert.Single(emotes.VisibleDiscovery);
        Assert.Equal(4, discoveryHandler.Requests.Count);

        // Advancing past the 2-minute TTL expires the cached entry.
        clock.Now = clock.Now.AddMinutes(3);
        Assert.False(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));
        discoveryHandler.Enqueue(200, DiscoveryJson(1, idA));
        await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1);
        Assert.Equal(5, discoveryHandler.Requests.Count);

        // Exceeding MaxDiscoveryCacheEntries (32) evicts the oldest entry.
        for (var i = 0; i < 34; i++)
        {
            clock.Now = clock.Now.AddSeconds(1);
            emotes.Filter.Query = $"q{i}";
            discoveryHandler.Enqueue(200, DiscoveryJson(1, idA));
            await emotes.LoadDiscoveryAsync(DiscoveryMode.Trending, 1);
        }

        emotes.Filter.Query = "q0";
        Assert.False(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));
        emotes.Filter.Query = "q33";
        Assert.True(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));

        emotes.ClearDiscoveryCache();
        Assert.False(emotes.TryApplyCachedDiscovery(DiscoveryMode.Trending));
    }

    [Fact]
    public void AtomicFileWritesTextAndBytesAndLeavesNoTempFiles()
    {
        var dir = Path.Join(Path.GetTempPath(), $"botge-atomic-{Guid.NewGuid():N}");
        _ = Directory.CreateDirectory(dir);
        try
        {
            var textPath = Path.Join(dir, "sample.txt");
            var binPath = Path.Join(dir, "sample.bin");

            Botge.Configuration.AtomicFile.WriteAllText(textPath, "v1");
            Botge.Configuration.AtomicFile.WriteAllText(textPath, "v2");
            Assert.Equal("v2", File.ReadAllText(textPath));

            Botge.Configuration.AtomicFile.WriteAllBytes(binPath, [1, 2, 3]);
            Botge.Configuration.AtomicFile.WriteAllBytes(binPath, [4, 5]);
            Assert.Equal<byte>([4, 5], File.ReadAllBytes(binPath));

            Assert.Equal(2, Directory.GetFiles(dir).Length);
        }
        finally
        {
            Directory.Delete(dir, recursive: true);
        }
    }

    private static string DiscoveryJson(int pageCount, params string[] ids)
    {
        var items = string.Join(
            ",",
            ids.Select(static id =>
                $$"""{"id":"{{id}}","defaultName":"Emote{{id[..4]}}","flags":{"animated":false,"nsfw":false,"private":false,"publicListed":true},"images":[{"url":"https://cdn.7tv.app/emote/{{id}}/2x.webp"}]}"""));
        return "{\"data\":{\"emotes\":{\"search\":{\"pageCount\":"
            + pageCount.ToString(System.Globalization.CultureInfo.InvariantCulture)
            + ",\"items\":[" + items + "]}}}}";
    }

    private sealed class OversizeHandler(bool withContentLength, int size) : HttpMessageHandler
    {
        protected override async Task<HttpResponseMessage> SendAsync(
            HttpRequestMessage request,
            CancellationToken cancellationToken)
        {
            await Task.Yield();
            return new HttpResponseMessage(HttpStatusCode.OK)
            {
                Content = new OversizeContent(withContentLength, size),
            };
        }
    }

    private sealed class OversizeContent(bool withContentLength, int size) : HttpContent
    {
        protected override async Task SerializeToStreamAsync(Stream stream, TransportContext? context)
        {
            var chunk = new byte[32 * 1024];
            var remaining = size;
            while (remaining > 0)
            {
                var count = Math.Min(chunk.Length, remaining);
                await stream.WriteAsync(chunk.AsMemory(0, count)).ConfigureAwait(false);
                remaining -= count;
            }
        }

        protected override bool TryComputeLength(out long length)
        {
            if (withContentLength)
            {
                length = size;
                return true;
            }

            length = 0;
            return false;
        }
    }

    private sealed class FlakyConnector : ISocketConnector
    {
        private int _attempt;

        public IMessageSocket Connect(Uri url) => new Socket(++_attempt);

        private sealed class Socket(int attempt) : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) => ValueTask.CompletedTask;

            public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
            {
                cancellationToken.ThrowIfCancellationRequested();
                await Task.Yield();
                yield return attempt == 1 ? throw new WebSocketException("drop") : "{}";
            }

            public ValueTask DisposeAsync() => ValueTask.CompletedTask;
        }
    }

    private sealed class DisconnectingConnector : ISocketConnector
    {
        public IMessageSocket Connect(Uri url) => new Socket();

        private sealed class Socket : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) => ValueTask.CompletedTask;

            public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
            {
                yield return """{"type":"future"}""";
                await Task.Yield();
                throw new WebSocketException("gone");
            }

            public ValueTask DisposeAsync() => ValueTask.CompletedTask;
        }
    }

    private sealed class SlowTokenHandler : HttpMessageHandler
    {
        private readonly TaskCompletionSource _started = new(TaskCreationOptions.RunContinuationsAsynchronously);
        private readonly TaskCompletionSource<string> _body = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public int Calls { get; private set; }
        public Task Started => _started.Task;

        public void Release(string json) => _body.TrySetResult(json);

        protected override async Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken)
        {
            Calls++;
            _ = _started.TrySetResult();
            var json = await _body.Task.WaitAsync(cancellationToken).ConfigureAwait(false);
            return new HttpResponseMessage(HttpStatusCode.OK)
            {
                Content = new StringContent(json, Encoding.UTF8, "application/json"),
            };
        }
    }

    private sealed class TimeoutHandler : HttpMessageHandler
    {
        protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken) =>
            Task.FromException<HttpResponseMessage>(new TaskCanceledException("timeout"));
    }

    private sealed class FaultingHandler(Func<Exception> factory) : HttpMessageHandler
    {
        protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken) =>
            Task.FromException<HttpResponseMessage>(factory());
    }

    private sealed class ErrorOnReceiveConnector(Exception? error) : ISocketConnector
    {
        public IMessageSocket Connect(Uri url) => new Socket(error);

        private sealed class Socket(Exception? error) : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) => ValueTask.CompletedTask;

            public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
            {
                cancellationToken.ThrowIfCancellationRequested();
                await Task.Yield();
                if (error is not null)
                {
                    throw error;
                }

                yield break;
            }

            public ValueTask DisposeAsync() => ValueTask.CompletedTask;
        }
    }

    private sealed class DummyBrowser : IBrowser
    {
        public void Open(Uri url)
        {
        }
    }
}
