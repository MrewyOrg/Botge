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
        var (api, _) = WatchTests.ApiTestsClient(handler);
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
        var (api, _) = WatchTests.ApiTestsClient(handler);
        var sockets = new DisconnectingConnector();
        var disconnected = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        await using var guess = new GuessModel(api, sockets, "1");
        guess.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(GuessModel.Notice) && guess.Notice == "The room connection closed.")
            {
                disconnected.TrySetResult();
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
                    closed.TrySetResult();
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
        await Assert.ThrowsAnyAsync<OperationCanceledException>(() => renew1);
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

        Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("[]"));
        Assert.Throws<ApiException>(() => GameMessage.Parse("[]"));
        Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"state"}"""));
        Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"state","state":{"phase":"round","round":-1,"rounds":1,"roundMs":100}}"""));
        Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":"error","message":123}"""));
        Assert.Null(GameMessage.Parse("""{"type":"future_event"}"""));
    }

    [Fact]
    public async Task ModelsAndConfigAndImagesEnforceInvariants()
    {
        var filter = new EmoteFilter { Tags = "Funny, CAT" };
        Assert.Equal(["funny", "cat"], filter.TagTerms);

        Assert.Throws<ConfigurationException>(() => AppConfiguration.Parse(
            "https://botge.example.com/app/v1", "12345678901234567", false, "+4317"));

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
                Assert.Equal(
                    ConfigurationFailure.InvalidApiBaseUrl,
                    Assert.Throws<ConfigurationException>(() => LocalConfiguration.Load(directory.FullName, false)).Failure);
                File.SetUnixFileMode(cfgFile, UnixFileMode.UserRead | UnixFileMode.UserWrite);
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
        var (api, _) = WatchTests.ApiTestsClient(handler);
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
        var (api, _) = WatchTests.ApiTestsClient(handler);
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
        using var session = new AuthSession(oauth, new HttpClient(new ScriptedHandler()), store, new FixedClock(now));
        var api = new BotgeApi(new Uri("https://botge.example.com/app/v1/"), session, new HttpClient(timeout));
        var network = await Assert.ThrowsAsync<ApiException>(() => api.GuildsAsync());
        Assert.Equal(ApiFailure.Network, network.Failure);

        var bodyless = new ScriptedHandler();
        bodyless.Enqueue(500, """{"message":""}""");
        var (api2, _) = WatchTests.ApiTestsClient(bodyless);
        var error = await Assert.ThrowsAsync<ApiException>(() => api2.GuildsAsync());
        Assert.Equal("Unavailable", error.Message);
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
                if (attempt == 1)
                {
                    throw new WebSocketException("drop");
                }

                yield return "{}";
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
            _started.TrySetResult();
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
