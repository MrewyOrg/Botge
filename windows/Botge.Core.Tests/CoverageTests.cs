using System.Net;
using System.Net.Http;
using System.Runtime.CompilerServices;
using System.Text;
using System.Text.Json;
using Xunit;

namespace Botge.Core.Tests;

public sealed class CoverageTests
{
    [Fact]
    public async Task ApiCoversMutationsFailuresAndSockets()
    {
        var apiHandler = new ScriptedHandler();
        apiHandler.Enqueue(200, """{"message":"added"}""");
        apiHandler.Enqueue(200, """{"message":"removed"}""");
        apiHandler.Enqueue(200, """{"color":"FF00AA"}""");
        apiHandler.Enqueue(200, """{"color":""}""");
        apiHandler.Enqueue(200, """{"color":"nope"}""");
        apiHandler.Enqueue(200, """{"sevenTvSet":null,"allowEveryone":true,"allowedRoles":[],"roles":[]}""");
        apiHandler.Enqueue(200, "not-json");
        apiHandler.Enqueue(401, "not-json");
        apiHandler.Enqueue(401, """{"code":"oauth_expired","message":"expired"}""");
        apiHandler.Enqueue(401, """{"code":"oauth_expired","message":"still"}""");
        apiHandler.EnqueueThrow();
        var sessionHandler = new ScriptedHandler();
        sessionHandler.Enqueue(200, Token("b"));
        using var client = Client(apiHandler, sessionHandler);
        var (api, _) = client;

        Assert.Equal("added", await api.AddEmoteAsync("1", "a"));
        Assert.Equal("removed", await api.RemoveEmoteAsync("1", "a"));
        Assert.Equal("FF00AA", (await api.SaveBorderAsync("1", BorderColor.White))!.Hex);
        Assert.Null(await api.SaveBorderAsync("1", null));
        Assert.Equal(ApiFailure.Malformed, (await Assert.ThrowsAsync<ApiException>(() => api.SaveBorderAsync("1", BorderColor.White))).Failure);
        var saved = await api.SaveEmotePolicyAsync("1", new EmotePolicy { AllowsEveryone = true });
        Assert.True(saved.Policy.AllowsEveryone);
        Assert.Equal(ApiFailure.Malformed, (await Assert.ThrowsAsync<ApiException>(() => api.CatalogAsync("1"))).Failure);
        Assert.Equal(ApiFailure.SignedOut, (await Assert.ThrowsAsync<ApiException>(() => api.GuildsAsync())).Failure);
        Assert.Equal(
            ApiFailure.SignedOut,
            (await Assert.ThrowsAsync<ApiException>(() => api.GuildsAsync())).Failure);
        Assert.Equal(ApiFailure.Network, (await Assert.ThrowsAsync<ApiException>(() => api.GuildsAsync())).Failure);
        Assert.Equal(ApiFailure.Rejected, (await Assert.ThrowsAsync<ApiException>(() => api.SaveVoiceAsync("1", new VoiceSettings { Status = new string('a', 200) }))).Failure);
        Assert.Equal(
            ApiFailure.Rejected,
            (await Assert.ThrowsAsync<ApiException>(() => api.SaveEmotePolicyAsync(
                "1",
                new EmotePolicy { AllowedRoleIds = [.. Enumerable.Range(0, 26).Select(static index => index.ToString())] }))).Failure);
        Assert.Equal(ApiFailure.Rejected, (await Assert.ThrowsAsync<ApiException>(() => api.ChangeEmotesAsync("1", EmoteAction.Remove, []))).Failure);
        Assert.Null(api.ImageUrl(""));
        using var localSessionHttp = new HttpClient(new ScriptedHandler());
        using var localSession = SignedSession(localSessionHttp);
        using var localApiHttp = new HttpClient(new ScriptedHandler());
        Assert.Equal("ws", new BotgeApi(new Uri("http://127.0.0.1/app/v1/"), localSession, localApiHttp)
            .SocketUrl("game/ws").Scheme);
    }

    [Fact]
    public async Task SessionCoversSharedRenewalSignOutAndNetwork()
    {
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        var holding = new HoldingHandler();
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            """{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"2020-01-01T00:00:00Z","Scope":"identify"}"""));
        using var session = new AuthSession(oauth, new HttpClient(holding), store, new FixedClock(DateTimeOffset.UnixEpoch));
        var first = session.RenewAsync();
        await holding.Started;
        var second = session.RenewAsync();
        holding.Release(Token("b"));
        Assert.Equal("b", (await first).AccessToken);
        Assert.Equal("b", (await second).AccessToken);
        Assert.Equal(1, holding.Calls);

        var interrupted = new HoldingHandler();
        var interruptStore = new MemorySecretStore();
        interruptStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            """{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"2020-01-01T00:00:00Z","Scope":"identify"}"""));
        using var interrupt = new AuthSession(oauth, new HttpClient(interrupted), interruptStore, new FixedClock(DateTimeOffset.UnixEpoch));
        var pending = interrupt.RenewAsync();
        await interrupted.Started;
        await interrupt.SignOutAsync();
        interrupted.Release(Token("c"));
        _ = await Assert.ThrowsAsync<SignedOutException>(() => pending);

        using var signedOut = new AuthSession(oauth, new HttpClient(new ScriptedHandler()), new MemorySecretStore());
        _ = await Assert.ThrowsAsync<SignedOutException>(() => signedOut.RenewAsync());
        await signedOut.SignOutAsync();

        var failing = new ScriptedHandler();
        failing.EnqueueThrow();
        failing.EnqueueThrow();
        using var flaky = new AuthSession(oauth, new HttpClient(failing), new MemorySecretStore());
        var error = await Assert.ThrowsAsync<LoginException>(() => flaky.SignInAsync("code", Pkce.FromVerifier("verifier")));
        Assert.Equal(LoginFailure.Network, error.Failure);
        await flaky.SignOutAsync();
    }

    [Fact]
    public async Task DiscoveryPageAndUnsafeItems()
    {
        const string id = "aaaaaaaaaaaaaaaaaaaaaaaaaa";
        var json = Page(id, extraImages: true);
        var handler = new ScriptedHandler();
        handler.Enqueue(200, json);
        handler.Enqueue(503, "{}");
        handler.EnqueueThrow();
        using var discoveryHttp = new HttpClient(handler);
        var discovery = new SevenTvDiscovery(discoveryHttp);
        var filter = new EmoteFilter
        {
            Query = " cat ",
            Motion = MotionFilter.Animated,
            Overlay = OverlayFilter.Regular,
            Tags = "meme, meme, ",
        };
        var page = await discovery.PageAsync(DiscoveryMode.Trending, 2, filter);
        Assert.Equal(2, page.PageCount);
        Assert.NotNull(page.Emotes[0].Preview);
        Assert.Equal(ApiFailure.Unavailable, (await Assert.ThrowsAsync<ApiException>(() => discovery.PageAsync(DiscoveryMode.Top, 1, new EmoteFilter()))).Failure);
        Assert.Equal(ApiFailure.Network, (await Assert.ThrowsAsync<ApiException>(() => discovery.PageAsync(DiscoveryMode.Top, 1, new EmoteFilter()))).Failure);
        Assert.Contains("defaultZeroWidth", SevenTvDiscovery.RequestBody(DiscoveryMode.Trending, 1, filter), StringComparison.Ordinal);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("""{"data":{"emotes":{"search":{"pageCount":-1,"items":[]}}}}""")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("""{"data":{}}""")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("{")).Failure);
        var dropped = SevenTvDiscovery.Parse(Page(id, flags: """{"animated":false,"nsfw":false,"private":true,"publicListed":true}"""));
        const string gaps = """
        {"data":{"emotes":{"search":{"pageCount":1,"items":[
          {"id":"aaaaaaaaaaaaaaaaaaaaaaaaaa","defaultName":"","flags":{}},
          {"id":"aaaaaaaaaaaaaaaaaaaaaaaaaa","defaultName":"Cat"},
          {"id":"aaaaaaaaaaaaaaaaaaaaaaaaaa","defaultName":"Cat","flags":{"publicListed":true},"images":[{"url":"https://cdn.example/nope.webp"}],"tags":"meme"}
        ]}}}}
        """;
        Assert.Empty(SevenTvDiscovery.Parse(gaps).Emotes);
        Assert.Empty(dropped.Emotes);
        Assert.False(SevenTvId.IsValid("zzzzzzzzzzzzzzzzzzzzzzzz"));
        Assert.False(SevenTvId.IsValid("bad id"));
    }

    [Fact]
    public async Task ModelsCoverRoomsFiltersAndCommands()
    {
        var state = Assert.IsType<GameMessage.RoomState>(GameMessage.Parse(
            """{"type":"state","state":{"phase":"final","round":1,"rounds":1,"roundMs":1000,"image":"img","answer":"cat","winner":"a","points":3,"notice":"ok","players":[{"id":"a","score":3},{"id":"b","score":1}],"guesses":[{"id":"b","text":"no"}]}}""")).Value;
        Assert.Equal("img", state.Image);
        Assert.Equal("cat", state.Answer);
        Assert.Equal("a", state.Winner);
        Assert.Equal(3, state.Points);
        Assert.Equal("ok", state.Notice);
        Assert.Equal("no", state.Guesses[0].Text);
        _ = Assert.IsType<MatchResult.Won>(state.Result);
        _ = Assert.IsType<MatchResult.NobodyScored>((state with { Players = [] }).Result);
        Assert.False((state with { Phase = GamePhase.Lobby }).IsPlaying);
        Assert.Null((state with { Phase = GamePhase.Lobby }).Result);
        Assert.Equal("longer", (state with { Phase = GamePhase.Lobby, Hint = "ab" }).LimitedGuess("longer"));
        Assert.Null(state.Rank("missing"));
        Assert.Equal(GameState.EndBlur, GameState.Blur(5, 0), 3);
        Assert.Equal("{\"type\":\"start\"}", GameCommand.Start());
        Assert.Equal("closed", Assert.IsType<GameMessage.RoomError>(GameMessage.Parse("""{"type":"error","message":"closed"}""")).Reason);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("{")).Failure);
        Assert.Equal(ApiFailure.Malformed, Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"state","state":{"phase":"lobby","round":-1,"rounds":1,"roundMs":1}}""")).Failure);
        Assert.Equal("app-ABC234", GameRoomCode.Parse("  app-abc234  ")!.InstanceId);
        Assert.Null(GameRoomCode.Parse("!!!"));
        Assert.Null(GameRoomCode.Parse(new string('A', 33)));
        var odd = new CatalogEmote { Name = "Cat", Source = (EmoteSource)9, Image = "/x", IsAnimated = false };
        Assert.Contains("9", odd.FilterTags[0], StringComparison.Ordinal);
        Assert.Equal("9|/x", odd.Key);
        var catalog = new Catalog([odd], true, false);
        Assert.Same(odd, Assert.Single(catalog.Emotes));
        Assert.True(catalog.CanManageEmotes);
        Assert.False(catalog.CanComposeDiscovery);
        var guild = new SharedGuild("1", "Home", new Uri("https://cdn.example/icon.png"), true);
        Assert.Equal("https://cdn.example/icon.png", guild.Icon!.AbsoluteUri);
        _ = Assert.Throws<NotSupportedException>(() => JsonSerializer.Serialize(
            new EmotePolicyOptions(new EmotePolicy(), []),
            BotgeJson.Options));
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z", System.Globalization.CultureInfo.InvariantCulture);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() =>
            DiscordOAuth.Tokens(200, """{"access_token":"","expires_in":10,"token_type":"Bearer"}""", now)).Failure);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() =>
            DiscordOAuth.Tokens(200, """{"access_token":"a","expires_in":0,"token_type":"Bearer"}""", now)).Failure);
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        Assert.Contains("code_verifier=verifier", oauth.TokenBody("code", Pkce.FromVerifier("verifier")), StringComparison.Ordinal);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() =>
            oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/callback?state=s&code="), "s")).Failure);
        Assert.Equal("access_denied", Assert.Throws<LoginException>(() =>
            oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/callback?error=access_denied&state=s"), "s")).Detail);
        Assert.Equal(65535, AppConfiguration.Parse("https://botge.example.com/app/v1", "12345678901234567", false, "65535").RedirectPort);
        Assert.EndsWith("/app/v1/", AppConfiguration.Parse("https://botge.example.com/app/v1", "12345678901234567", false).ApiBaseUrl.AbsoluteUri, StringComparison.Ordinal);
        Assert.Null(new VoiceSettings { ChannelId = " ", Status = " " }.Normalized().ChannelId);
        Assert.Equal(ConfigurationFailure.InvalidApiBaseUrl, Assert.Throws<ConfigurationException>(() =>
            AppConfiguration.Parse("https://botge.example.com/app/v1#x", "12345678901234567", false)).Failure);
        Assert.Equal(Uri.UriSchemeHttp, AppConfiguration.Parse("http://[::1]/app/v1", "12345678901234567", true).ApiBaseUrl.Scheme);
        Assert.Equal(Uri.UriSchemeHttp, AppConfiguration.Parse("http://169.254.1.1/app/v1", "12345678901234567", true).ApiBaseUrl.Scheme);
        Assert.Equal(Uri.UriSchemeHttp, AppConfiguration.Parse("http://172.31.0.1/app/v1", "12345678901234567", true).ApiBaseUrl.Scheme);
        Assert.Equal(
            ConfigurationFailure.InvalidApiBaseUrl,
            Assert.Throws<ConfigurationException>(() => AppConfiguration.Parse("http://example.com/app/v1", "12345678901234567", true)).Failure);
        Assert.False(AppConfiguration.IsSnowflake("1234567890123456"));
        Assert.False(AppConfiguration.IsSnowflake("123456789012345678901"));
    }

    [Fact]
    public async Task ViewModelsCoverTheRemainingCommands()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(500, "not-json");
        handler.Enqueue(200, """{"guilds":[]}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var shell = new ShellModel(api);
        await shell.LoadAsync();
        Assert.Equal(ApiFailure.Unavailable.ToString(), shell.Error);
        shell.Section = AppSection.Emotes;
        await shell.LoadAsync();
        Assert.Null(shell.GuildId);
        shell.SelectGuild("missing");
        shell.SelectGuild("missing");
        Assert.Null(shell.Guild);
        Assert.Empty(shell.Guilds);

        var discoveryHandler = new ScriptedHandler();
        discoveryHandler.Enqueue(200, Page("aaaaaaaaaaaaaaaaaaaaaaaaaa", extraImages: false));
        discoveryHandler.Enqueue(200, Page("bbbbbbbbbbbbbbbbbbbbbbbbbb", extraImages: false));
        using var discoveryHttp = new HttpClient(discoveryHandler);
        var emotes = new EmotesModel(api, new SevenTvDiscovery(discoveryHttp), "1");
        await emotes.LoadTrendingAsync(1);
        Assert.True(emotes.HasMoreDiscovery);
        await emotes.LoadTrendingAsync(2);
        Assert.False(emotes.HasMoreDiscovery);
        Assert.Equal(DiscoveryMode.Trending, emotes.Discovery);
        Assert.Equal(2, emotes.DiscoveryPage);
        Assert.Equal(2, emotes.Trending.Count);
        handler.Enqueue(200, "{\"emotes\":[],\"canManageEmotes\":true,\"canComposeDiscovery\":false}");
        await emotes.LoadAsync();
        Assert.NotNull(emotes.Catalog);
        Assert.Empty(emotes.Visible);
        for (var index = 0; index < BotgeApi.MaxBatch; index++)
        {
            Assert.True(emotes.Toggle(index.ToString()));
        }

        Assert.False(emotes.Toggle("overflow"));
        Assert.True(emotes.Toggle("0"));
        Assert.Empty(emotes.Visible);

        var settingsHandler = new ScriptedHandler();
        settingsHandler.Enqueue(200, """{"voice":{"channelId":null,"statusEnabled":false},"channels":[]}""");
        settingsHandler.Enqueue(200, """{"sevenTvSet":null,"allowEveryone":false,"allowedRoles":[],"roles":[]}""");
        settingsHandler.Enqueue(200, """{"color":""}""");
        settingsHandler.Enqueue(200, """{"voice":{"channelId":"1","statusEnabled":true},"channels":[{"id":"1","name":"General"}]}""");
        settingsHandler.Enqueue(200, """{"sevenTvSet":null,"allowEveryone":true,"allowedRoles":[],"roles":[]}""");
        settingsHandler.Enqueue(200, """{"color":"FFFFFF"}""");
        using var settingsClient = WatchTests.ApiTestsClient(settingsHandler);
        var (settingsApi, _) = settingsClient;
        var settings = new ServerSettingsModel(settingsApi, "1");
        await settings.LoadAsync();
        await settings.SaveAsync();
        settings.EditVoice(new VoiceSettings { ChannelId = "1", IsStatusEnabled = true });
        settings.EditPolicy(new EmotePolicy { AllowsEveryone = true });
        settings.EditBorder(BorderColor.White);
        await settings.SaveAsync();
        Assert.Equal("FFFFFF", settings.Border!.Hex);
        Assert.True(settings.Policy.AllowsEveryone);
        settings.Discard();

        var gameHandler = new ScriptedHandler();
        gameHandler.Enqueue(200, """{"ticket":"t","userId":"me"}""");
        gameHandler.Enqueue(200, """{"ticket":"t2","userId":"me"}""");
        using var gameClient = WatchTests.ApiTestsClient(gameHandler);
        var (gameApi, _) = gameClient;
        var sockets = new FakeConnector();
        sockets.Enqueue(
        [
            """{"type":"state","state":{"phase":"lobby","round":0,"rounds":0,"roundMs":0,"players":[]}}""",
            """{"type":"wrong"}""",
            """{"type":"error","message":"closed"}""",
        ]);
        var guess = new GuessModel(gameApi, sockets, "1");
        var closed = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        guess.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(GuessModel.Notice) && guess.Notice == "closed")
            {
                _ = closed.TrySetResult();
            }
        };
        await guess.StartAsync();
        await guess.SubmitAsync();
        guess.Draft = "same";
        guess.Draft = "same";
        await guess.CreateAsync();
        await closed.Task.WaitAsync(TimeSpan.FromSeconds(5));
        Assert.True(guess.WasWrong);
        Assert.Equal("closed", guess.Notice);
        Assert.Null(guess.State);
        Assert.Null(guess.Room);
        await guess.StartAsync();
        guess.Draft = new string('a', GameCommand.MaxGuessBytes + 1);
        await guess.SubmitAsync();
        Assert.DoesNotContain(sockets.Sent, static text => text.Contains("start", StringComparison.Ordinal));
        Assert.DoesNotContain(sockets.Sent, static text => text.Contains("\"guess\"", StringComparison.Ordinal));
        await guess.LeaveAsync();

        gameHandler.Enqueue(200, """{"ticket":"bad","userId":"me"}""");
        sockets.Enqueue(["{"]);
        var malformed = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        guess.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(GuessModel.Notice) && !string.IsNullOrEmpty(guess.Notice))
            {
                _ = malformed.TrySetResult();
            }
        };
        await guess.JoinAsync(GameRoomCode.Parse("ABC234")!);
        await malformed.Task.WaitAsync(TimeSpan.FromSeconds(5));
        Assert.False(string.IsNullOrEmpty(guess.Notice));
        await guess.LeaveAsync();

        gameHandler.Enqueue(200, """{"ticket":"closed","userId":"me"}""");
        var failing = new SendFailure();
        var failed = new GuessModel(gameApi, failing, "1");
        _ = await Assert.ThrowsAsync<System.Net.WebSockets.WebSocketException>(() => failed.JoinAsync(GameRoomCode.Parse("ABC234")!));
        Assert.True(failing.Disposed);
    }

    [Fact]
    public async Task WatchStopsOnCancelMalformedFramesAndSignedOut()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"ticket":"t"}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        using var cancelled = new CancellationTokenSource();
        var socket = new CancellableConnector();
        var watch = new CatalogWatch(api, socket);
        await watch.RunAsync("1", () =>
        {
            cancelled.Cancel();
            return Task.CompletedTask;
        }, cancelled.Token);

        handler.Enqueue(200, """{"ticket":"t2"}""");
        var broken = new ThrowingConnector(new InvalidOperationException("closed"));
        var pauses = 0;
        var retry = new CatalogWatch(api, broken, (_, _) =>
        {
            pauses++;
            return pauses == 1 ? Task.CompletedTask : throw new OperationCanceledException();
        });
        await retry.RunAsync("1", () => Task.CompletedTask, CancellationToken.None);

        handler.Enqueue(200, """{"ticket":"t3"}""");
        var io = new CatalogWatch(api, new ThrowingConnector(new IOException("reset")), (_, _) => throw new OperationCanceledException());
        await io.RunAsync("1", () => Task.CompletedTask, CancellationToken.None);

        var empty = new MemorySecretStore();
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var emptySessionHttp = new HttpClient(new ScriptedHandler());
        using var session = new AuthSession(oauth, emptySessionHttp, empty);
        using var signedOutApiHttp = new HttpClient(new ScriptedHandler());
        var signedOutApi = new BotgeApi(new Uri("https://botge.example.com/app/v1"), session, signedOutApiHttp);
        Assert.Equal("wss://botge.example.com/app/v1/catalog/ws", signedOutApi.SocketUrl("catalog/ws").AbsoluteUri);
        var denied = new CatalogWatch(signedOutApi, new FakeConnector());
        Assert.Equal(ApiFailure.SignedOut, (await Assert.ThrowsAsync<ApiException>(() =>
            denied.RunAsync("1", () => Task.CompletedTask, CancellationToken.None))).Failure);
    }

    private static ApiClientScope Client(ScriptedHandler apiHandler, ScriptedHandler sessionHandler)
    {
        var sessionHttp = new HttpClient(sessionHandler);
        var session = SignedSession(sessionHttp);
        var apiHttp = new HttpClient(apiHandler);
        return new ApiClientScope(
            new BotgeApi(new Uri("https://botge.example.com/app/v1/"), session, apiHttp),
            session,
            sessionHttp,
            apiHttp);
    }

    private static AuthSession SignedSession(HttpClient sessionHttp)
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z", System.Globalization.CultureInfo.InvariantCulture);
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        return new AuthSession(
            new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback")),
            sessionHttp,
            store,
            new FixedClock(now));
    }

    private static string Token(string access) =>
        $$"""{"access_token":"{{access}}","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""";

    private static string Page(string id, bool extraImages = false, string? flags = null)
    {
        var tile = "https://cdn.7tv.app/emote/" + id + "/2x.webp";
        var images = extraImages
            ? "[{" + "\"url\":\"" + tile + "\"},{\"url\":\"https://cdn.7tv.app/emote/" + id + "/4x.webp\"}]"
            : "[{\"url\":\"" + tile + "\"}]";
        var flagText = flags ?? """{"animated":true,"nsfw":false,"private":false,"publicListed":true,"defaultZeroWidth":false}""";
        return "{\"data\":{\"emotes\":{\"search\":{\"pageCount\":2,\"items\":["
            + "{\"id\":\"" + id + "\",\"defaultName\":\"Cat\",\"tags\":[\"meme\",\" meme \",\"\"],\"flags\":"
            + flagText + ",\"images\":" + images + "}]}}}}";
    }

    private sealed class HoldingHandler : HttpMessageHandler
    {
        private readonly TaskCompletionSource _started = new(TaskCreationOptions.RunContinuationsAsynchronously);
        private readonly TaskCompletionSource<string> _body = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public int Calls { get; private set; }

        public Task Started => _started.Task;

        public void Release(string body) => _body.TrySetResult(body);

        protected override async Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken)
        {
            Calls++;
            if (Calls == 1)
            {
                _ = _started.TrySetResult();
                var json = await _body.Task.WaitAsync(cancellationToken).ConfigureAwait(false);
                return new HttpResponseMessage(HttpStatusCode.OK)
                {
                    Content = new StringContent(json, Encoding.UTF8, "application/json"),
                };
            }

            return new HttpResponseMessage(HttpStatusCode.NoContent);
        }
    }

    private sealed class SendFailure : ISocketConnector
    {
        public bool Disposed { get; private set; }

        public IMessageSocket Connect(Uri url) => new Socket(this);

        private sealed class Socket(SendFailure owner) : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) =>
                throw new System.Net.WebSockets.WebSocketException("closed");

            public async IAsyncEnumerable<string> ReceiveAsync(
                [EnumeratorCancellation] CancellationToken cancellationToken)
            {
                cancellationToken.ThrowIfCancellationRequested();
                await Task.Yield();
                yield break;
            }

            public ValueTask DisposeAsync()
            {
                owner.Disposed = true;
                return ValueTask.CompletedTask;
            }
        }
    }

    private sealed class ThrowingConnector(Exception error) : ISocketConnector
    {
        public IMessageSocket Connect(Uri url) => new Socket(error);

        private sealed class Socket(Exception error) : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) => ValueTask.CompletedTask;

            public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
            {
                cancellationToken.ThrowIfCancellationRequested();
                await Task.Yield();
                if (error is null)
                {
                    yield break;
                }

                throw error;
            }

            public ValueTask DisposeAsync() => ValueTask.CompletedTask;
        }
    }

    private sealed class CancellableConnector : ISocketConnector
    {
        public IMessageSocket Connect(Uri url) => new Socket();

        private sealed class Socket : IMessageSocket
        {
            public ValueTask SendAsync(string text, CancellationToken cancellationToken) => ValueTask.CompletedTask;

            public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
            {
                yield return """{"type":"watching"}""";
                yield return """{"type":"changed"}""";
                await Task.Yield();
                cancellationToken.ThrowIfCancellationRequested();
                yield break;
            }

            public ValueTask DisposeAsync() => ValueTask.CompletedTask;
        }
    }
}
