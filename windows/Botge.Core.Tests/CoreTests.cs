using System.Net;
using System.Runtime.CompilerServices;
using System.Text;
using Xunit;

namespace Botge.Core.Tests;

public sealed class ConfigurationTests
{
    [Fact]
    public void AcceptsHttpsAndASnowflake()
    {
        var configuration = AppConfiguration.Parse(
            "https://botge.example.com/botge-api/app/v1",
            "12345678901234567",
            allowsLocalHttp: false,
            redirectPort: "4317");
        Assert.Equal(4317, configuration.RedirectPort);
        Assert.True(AppConfiguration.IsSnowflake("123456789012345678"));
    }

    [Theory]
    [InlineData(null, "12345678901234567", false, null, ConfigurationFailure.MissingApiBaseUrl)]
    [InlineData("http://botge.example.com/app/v1", "12345678901234567", false, null, ConfigurationFailure.InvalidApiBaseUrl)]
    [InlineData("https://botge.example.com/app/v1?x=1", "12345678901234567", false, null, ConfigurationFailure.InvalidApiBaseUrl)]
    [InlineData("https://botge.example.com/app/v1", null, false, null, ConfigurationFailure.MissingApplicationId)]
    [InlineData("https://botge.example.com/app/v1", "nope", false, null, ConfigurationFailure.InvalidApplicationId)]
    [InlineData("https://botge.example.com/app/v1", "12345678901234567", false, "0", ConfigurationFailure.InvalidRedirectPort)]
    public void RejectsBadValues(string? url, string? id, bool local, string? port, ConfigurationFailure failure)
    {
        var error = Assert.Throws<ConfigurationException>(() => AppConfiguration.Parse(url, id, local, port));
        Assert.Equal(failure, error.Failure);
        Assert.False(string.IsNullOrWhiteSpace(error.Message));
    }

    [Theory]
    [InlineData("http://127.0.0.1:8080/app/v1")]
    [InlineData("http://10.0.0.8/app/v1")]
    [InlineData("http://192.168.1.9/app/v1")]
    [InlineData("http://172.16.0.4/app/v1")]
    [InlineData("http://localhost/app/v1")]
    [InlineData("http://botge.local/app/v1")]
    public void DebugBuildsAcceptLocalHttp(string url)
    {
        var configuration = AppConfiguration.Parse(url, "12345678901234567", allowsLocalHttp: true);
        Assert.Equal(Uri.UriSchemeHttp, configuration.ApiBaseUrl.Scheme);
    }

    [Fact]
    public void ReleaseBuildsRejectLocalHttp() =>
        Assert.Throws<ConfigurationException>(() =>
            AppConfiguration.Parse("http://127.0.0.1/app/v1", "12345678901234567", allowsLocalHttp: false));
}

public sealed class PkceTests
{
    [Fact]
    public void ChallengeIsS256OfTheVerifier()
    {
        var pair = Pkce.FromVerifier("verifier");
        Assert.Equal("verifier", pair.Verifier);
        Assert.Equal("iMnq5o6zALKXGivsnlom_0F5_WYda32GHkxlV7mq7hQ", pair.Challenge);
        Assert.Equal(43, Pkce.Create().Verifier.Length);
        Assert.Equal("OAuthTokens", new OAuthTokens("secret", null, DateTimeOffset.UnixEpoch, "identify").ToString());
    }

    [Fact]
    public void ExpiringTokensRenewEarly()
    {
        var now = DateTimeOffset.UnixEpoch;
        var fresh = new OAuthTokens("a", "r", now.AddMinutes(5), "identify");
        var soon = new OAuthTokens("a", "r", now.AddSeconds(10), "identify");
        Assert.False(fresh.IsExpiring(now));
        Assert.True(soon.IsExpiring(now));
    }
}

public sealed class OAuthTests
{
    private static DiscordOAuth Client() =>
        new("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));

    [Fact]
    public void AuthorizationUrlCarriesPkceAndState()
    {
        var pair = Pkce.FromVerifier("verifier");
        var url = Client().AuthorizationUrl(pair, "state-1");
        Assert.Contains("response_type=code", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains("client_id=12345678901234567", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains($"code_challenge={pair.Challenge}", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains("code_challenge_method=S256", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains("redirect_uri=http%3A%2F%2F127.0.0.1%3A4317%2Fcallback", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains("scope=identify", url.AbsoluteUri, StringComparison.Ordinal);
        Assert.Contains("state=state-1", url.AbsoluteUri, StringComparison.Ordinal);
    }

    [Fact]
    public void CallbackRequiresTheMatchingStateAndCode()
    {
        var oauth = Client();
        Assert.Equal("abc", oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/callback?code=abc&state=s"), "s"));
        Assert.Equal(LoginFailure.StateMismatch, Assert.Throws<LoginException>(() =>
            oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/callback?state=no&code=abc"), "s")).Failure);
        Assert.Equal(LoginFailure.Denied, Assert.Throws<LoginException>(() =>
            oauth.AuthorizationCode(new Uri("http://127.0.0.1:4317/callback?error=access_denied&state=s"), "s")).Failure);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() =>
            oauth.AuthorizationCode(new Uri("http://127.0.0.1:9/callback?code=abc&state=s"), "s")).Failure);
        Assert.True(new LoginException(LoginFailure.Network).IsRetryable);
        Assert.False(new LoginException(LoginFailure.Cancelled).IsRetryable);
    }

    [Fact]
    public void TokenBodyAndResponses()
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        var tokens = DiscordOAuth.Tokens(200, """{"access_token":"a","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r"}""", now);
        Assert.Equal("a", tokens.AccessToken);
        Assert.Equal(LoginFailure.Rejected, Assert.Throws<LoginException>(() => DiscordOAuth.Tokens(400, "{}", now)).Failure);
        Assert.Equal(LoginFailure.Network, Assert.Throws<LoginException>(() => DiscordOAuth.Tokens(500, "{}", now)).Failure);
        Assert.Equal(LoginFailure.Malformed, Assert.Throws<LoginException>(() => DiscordOAuth.Tokens(200, "{}", now)).Failure);
        Assert.Contains("grant_type=refresh_token", Client().RefreshBody("r"), StringComparison.Ordinal);
        Assert.Contains("token_type_hint=access_token", Client().RevokeBody("a"), StringComparison.Ordinal);
    }
}

public sealed class SessionTests
{
    [Fact]
    public async Task SignsInRenewsAndSignsOut()
    {
        var clock = new FixedClock(DateTimeOffset.Parse("2026-01-01T00:00:00Z"));
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"access_token":"a","expires_in":3600,"token_type":"bearer","scope":"identify","refresh_token":"r"}""");
        handler.Enqueue(200, """{"access_token":"b","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        handler.Enqueue(204, "");
        var store = new MemorySecretStore();
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var session = new AuthSession(oauth, new HttpClient(handler), store, clock);
        await session.SignInAsync("code", Pkce.FromVerifier("verifier"));
        Assert.True(session.IsSignedIn);
        Assert.Equal("a", await session.AccessTokenAsync());
        clock.Now = clock.Now.AddHours(2);
        Assert.Equal("b", await session.AccessTokenAsync());
        await session.SignOutAsync();
        Assert.False(session.IsSignedIn);
        _ = await Assert.ThrowsAsync<SignedOutException>(() => session.AccessTokenAsync());
    }

    [Fact]
    public async Task RejectedRefreshSignsOut()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(400, "{}");
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            """{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"2020-01-01T00:00:00Z","Scope":"identify"}"""));
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var session = new AuthSession(oauth, new HttpClient(handler), store, new FixedClock(DateTimeOffset.UnixEpoch));
        _ = await Assert.ThrowsAsync<SignedOutException>(() => session.RenewAsync());
        Assert.False(session.IsSignedIn);
    }

    [Fact]
    public async Task RenewalTheStoreRefusesIsStillUsed()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"access_token":"a","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r"}""");
        handler.Enqueue(200, """{"access_token":"b","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        var store = new FlakyStore();
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var session = new AuthSession(oauth, new HttpClient(handler), store, new FixedClock(DateTimeOffset.UnixEpoch));
        await session.SignInAsync("code", Pkce.FromVerifier("verifier"));
        store.FailsWrites = true;
        _ = await Assert.ThrowsAsync<IOException>(() => session.RenewAsync());

        // Discord may have spent r, so the renewed pair is used without another refresh.
        Assert.True(session.IsSignedIn);
        Assert.Equal("b", await session.AccessTokenAsync());
        Assert.Equal(2, handler.Requests.Count);
    }

    [Fact]
    public async Task SignOutTheStoreRefusesKeepsTheUserSignedIn()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"access_token":"a","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r"}""");
        handler.Enqueue(204, "");
        var store = new FlakyStore();
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        var clock = new FixedClock(DateTimeOffset.UnixEpoch);
        using var session = new AuthSession(oauth, new HttpClient(handler), store, clock);
        await session.SignInAsync("code", Pkce.FromVerifier("verifier"));
        store.FailsDeletes = true;
        _ = await Assert.ThrowsAsync<IOException>(() => session.SignOutAsync());

        // Nothing was forgotten or revoked, so this run and the next agree.
        Assert.True(session.IsSignedIn);
        _ = Assert.Single(handler.Requests);
        using (var relaunched = new AuthSession(oauth, new HttpClient(new ScriptedHandler()), store, clock))
        {
            Assert.True(relaunched.IsSignedIn);
        }

        store.FailsDeletes = false;
        await session.SignOutAsync();
        Assert.False(session.IsSignedIn);
        Assert.Null(store.Read(AuthSession.TokenKey));
    }

    [Fact]
    public async Task RejectedRefreshSignsOutEvenWhenTheStoreRefusesTheDelete()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(400, "{}");
        var store = new FlakyStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            """{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"2020-01-01T00:00:00Z","Scope":"identify"}"""));
        store.FailsDeletes = true;
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var session = new AuthSession(oauth, new HttpClient(handler), store, new FixedClock(DateTimeOffset.UnixEpoch));
        _ = await Assert.ThrowsAsync<SignedOutException>(() => session.RenewAsync());
        Assert.False(session.IsSignedIn);

        // Unreadable tokens are skipped even when they cannot be deleted.
        store.Write(AuthSession.TokenKey, "{"u8.ToArray());
        using var unreadable = new AuthSession(oauth, new HttpClient(handler), store);
        Assert.False(unreadable.IsSignedIn);
    }

    [Fact]
    public void DiscardsUnreadableTokens()
    {
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, "{"u8.ToArray());
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        using var session = new AuthSession(oauth, new HttpClient(new ScriptedHandler()), store);
        Assert.False(session.IsSignedIn);
        Assert.Null(store.Read(AuthSession.TokenKey));
    }
}

public sealed class ApiTests
{
    [Fact]
    public async Task RetriesOnceWhenTheTokenExpired()
    {
        var handler = new ScriptedHandler();
        var sessionHandler = new ScriptedHandler();
        sessionHandler.Enqueue(200, """{"access_token":"b","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        handler.Enqueue(401, """{"code":"oauth_expired","message":"expired"}""");
        handler.Enqueue(200, """{"guilds":[{"id":"1","name":"Home","administrator":true}]}""");
        using var client = Client(handler, sessionHandler, expiresSoon: false);
        var (api, _) = client;
        var guilds = await api.GuildsAsync();
        Assert.Equal("Home", guilds[0].Name);
        Assert.True(guilds[0].IsAdministrator);
        Assert.Equal(2, handler.Requests.Count);
        Assert.Equal("Bearer a", handler.Requests[0].Authorization);
        Assert.Equal("Bearer b", handler.Requests[1].Authorization);
        Assert.Equal("https://botge.example.com/app/v1/guilds", handler.Requests[0].Uri.AbsoluteUri);
        Assert.Equal(HttpMethod.Post, handler.Requests[0].Method);
    }

    [Fact]
    public async Task ClassifiesDenials()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(403, """{"message":"no"}""");
        using var client = Client(handler, handler, expiresSoon: false);
        var (api, _) = client;
        var error = await Assert.ThrowsAsync<ApiException>(() => api.CatalogAsync("1"));
        Assert.Equal(ApiFailure.PermissionDenied, error.Failure);
    }

    [Theory]
    [InlineData(404, ApiFailure.NotFound)]
    [InlineData(429, ApiFailure.Busy)]
    [InlineData(400, ApiFailure.Rejected)]
    [InlineData(500, ApiFailure.Unavailable)]
    public async Task ClassifiesStatuses(int status, ApiFailure failure)
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(status, """{"message":"x"}""");
        using var client = Client(handler, handler, expiresSoon: false);
        var (api, _) = client;
        var error = await Assert.ThrowsAsync<ApiException>(() => api.CatalogAsync("1"));
        Assert.Equal(failure, error.Failure);
    }

    [Fact]
    public async Task RoundImagesCarryTheBearerAndRenewOnce()
    {
        var handler = new ScriptedHandler();
        var sessionHandler = new ScriptedHandler();
        sessionHandler.Enqueue(200, """{"access_token":"b","expires_in":3600,"token_type":"Bearer","scope":"identify","refresh_token":"r2"}""");
        handler.Enqueue(401, """{"code":"oauth_expired","message":"expired"}""");
        handler.Enqueue(200, "GIF89a");
        using var client = Client(handler, sessionHandler, expiresSoon: false);
        var (api, _) = client;
        var url = api.ImageUrl("tok-1")!;

        var bytes = await api.RoundImageAsync(url);

        Assert.Equal("GIF89a"u8.ToArray(), bytes);
        Assert.Equal(2, handler.Requests.Count);
        Assert.All(handler.Requests, request => Assert.Equal(url, request.Uri));
        Assert.All(handler.Requests, static request => Assert.Equal(HttpMethod.Get, request.Method));
        Assert.Equal("Bearer a", handler.Requests[0].Authorization);
        Assert.Equal("Bearer b", handler.Requests[1].Authorization);
    }

    [Fact]
    public async Task RefusedRoundImagesAreReported()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(404, """{"message":"Not seated."}""");
        using var client = Client(handler, handler, expiresSoon: false);
        var (api, _) = client;

        var error = await Assert.ThrowsAsync<ApiException>(() => api.RoundImageAsync(api.ImageUrl("tok-1")!));

        Assert.Equal(ApiFailure.NotFound, error.Failure);
        Assert.Equal("Bearer a", Assert.Single(handler.Requests).Authorization);
    }

    [Fact]
    public async Task TheBearerNeverLeavesTheApisRoundImagePath()
    {
        var handler = new ScriptedHandler();
        using var client = Client(handler, handler, expiresSoon: false);
        var (api, _) = client;
        var image = api.ImageUrl("tok-1")!;
        Uri[] elsewhere =
        [
            new("https://elsewhere.example/game/image/tok-1"),
            new(image, "./"),
            new(image, "../user"),
            new(image.AbsoluteUri.Replace("tok-1", "../../user", StringComparison.Ordinal)),
        ];

        foreach (var url in elsewhere)
        {
            var error = await Assert.ThrowsAsync<ApiException>(() => api.RoundImageAsync(url));
            Assert.Equal(ApiFailure.Rejected, error.Failure);
        }

        Assert.Empty(handler.Requests);
    }

    [Fact]
    public async Task BatchRejectsDuplicatesAndTheImageTokenMustBeSafe()
    {
        using var client = Client(new ScriptedHandler(), new ScriptedHandler(), expiresSoon: false);
        var (api, _) = client;
        var duplicate = await Assert.ThrowsAsync<ApiException>(() => api.ChangeEmotesAsync("1", EmoteAction.Add, ["a", "a"]));
        Assert.Equal(ApiFailure.Rejected, duplicate.Failure);
        Assert.Null(api.ImageUrl("../x"));
        Assert.EndsWith("game/image/abc_1", api.ImageUrl("abc_1")!.AbsolutePath, StringComparison.Ordinal);
        Assert.Equal("wss", api.SocketUrl("game/ws").Scheme);
    }

    private static ApiClientScope Client(
        ScriptedHandler apiHandler,
        ScriptedHandler sessionHandler,
        bool expiresSoon)
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        var store = new MemorySecretStore();
        var tokens = new OAuthTokens("a", "r", expiresSoon ? now : now.AddHours(1), "identify");
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{tokens.ExpiresAt:O}}","Scope":"identify"}"""));
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));
        var sessionHttp = new HttpClient(sessionHandler);
        var session = new AuthSession(oauth, sessionHttp, store, new FixedClock(now));
        var apiHttp = new HttpClient(apiHandler);
        var api = new BotgeApi(new Uri("https://botge.example.com/app/v1/"), session, apiHttp);
        return new ApiClientScope(api, session, sessionHttp, apiHttp);
    }
}

public sealed class CatalogTests
{
    [Fact]
    public void FilterAndBorderAndRoomCode()
    {
        var emote = new CatalogEmote
        {
            Name = "Cat",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/a/2x.webp",
            IsAnimated = true,
            IsOverlay = true,
            IsAdded = true,
            Tags = ["meme"],
            SevenTvId = "aaaaaaaaaaaaaaaaaaaaaaaaaa",
        };
        var filter = new EmoteFilter { Query = "ca", Motion = MotionFilter.Animated, Overlay = OverlayFilter.Overlaying, ShowsOnlyAdded = true, Tags = "mem" };
        Assert.True(filter.Matches(emote));
        Assert.True(new EmoteFilter().Matches(emote));
        Assert.False(new EmoteFilter { Query = "dog" }.Matches(emote));
        Assert.False(new EmoteFilter { Motion = MotionFilter.Still }.Matches(emote));
        Assert.False(new EmoteFilter { Overlay = OverlayFilter.Regular }.Matches(emote));
        Assert.False(new EmoteFilter { ShowsOnlyAdded = true }.Matches(emote with { IsAdded = false }));
        Assert.False(new EmoteFilter { Tags = "nope" }.Matches(emote));
        Assert.Equal(4, filter.ActiveCount);
        Assert.Equal("FFFFFF", BorderColor.White.Hex);
        Assert.Equal("FF00AA", BorderColor.Parse("#ff00aa")!.Hex);
        Assert.Null(BorderColor.Parse("nope"));
        Assert.Equal("app-K7QF2M", GameRoomCode.Parse("k7qf2m")!.InstanceId);
        Assert.Equal(GameRoomCode.Length, GameRoomCode.Random().Code.Length);
        Assert.Null(GameRoomCode.Parse(""));
        Assert.True(SevenTvId.IsValid("aaaaaaaaaaaaaaaaaaaaaaaa"));
        Assert.True(SevenTvId.IsValid("aaaaaaaaaaaaaaaaaaaaaaaaaa"));
        Assert.False(SevenTvId.IsValid("no"));
    }

    [Fact]
    public void GameStateBlurRankAndLimit()
    {
        var state = GameMessage.Parse(
            """{"type":"state","state":{"phase":"round","round":1,"rounds":3,"roundMs":10000,"remainingMs":-5,"hint":"c_","players":[{"id":"a","score":2},{"id":"b","score":2}],"guesses":[]}}""");
        var room = Assert.IsType<GameMessage.RoomState>(state).Value;
        Assert.Equal(0, room.RemainingMilliseconds);
        Assert.Equal(1, room.Rank("b"));
        Assert.Equal("c_", room.LimitedGuess("c_t_extra"));
        Assert.Equal(GameState.StartBlur, GameState.Blur(10, 10), 3);
        _ = Assert.IsType<GameMessage.WrongGuess>(GameMessage.Parse("""{"type":"wrong"}"""));
        _ = Assert.IsType<MatchResult.Tie>(room with { Phase = GamePhase.Final } is { } final ? final.Result : null);
        Assert.Null(GameMessage.Parse("""{"type":"nope"}"""));
        _ = Assert.Throws<ApiException>(() => GameMessage.Parse("""{"type":123}"""));
        Assert.Contains("\"type\":\"guess\"", GameCommand.Guess("cat"), StringComparison.Ordinal);
    }

    [Fact]
    public void VoiceAndPolicyNormalize()
    {
        var voice = new VoiceSettings { Status = "  hi  ", IsStatusEnabled = true };
        Assert.Equal("hi", voice.Normalized().Status);
        Assert.True(voice.IsStatusValid);
        Assert.False(new VoiceSettings { Status = new string('a', 200) }.IsStatusValid);
        var policy = new EmotePolicy { SevenTvSet = "  ", AllowedRoleIds = ["1"] };
        Assert.Null(policy.Normalized().SevenTvSet);
        Assert.True(policy.IsValid);
        var options = new VoiceOptions
        {
            Settings = new VoiceSettings { ChannelId = "missing" },
            Channels = [new VoiceChannel("1", "General")],
        };
        Assert.Equal("Unavailable Channel", options.Choices[^1].Name);
        var roles = new EmotePolicyOptions(new EmotePolicy { AllowedRoleIds = ["gone"] }, [new GuildRole("1", "Mod")]);
        Assert.Equal("Unavailable Role", roles.Choices[^1].Name);
    }

    [Fact]
    public void DiscoveryDropsUnsafeEmotes()
    {
        const string json = """
        {"data":{"emotes":{"search":{"pageCount":2,"items":[
          {"id":"aaaaaaaaaaaaaaaaaaaaaaaaaa","defaultName":"Cat","tags":[" meme ",1],"flags":{"animated":true,"nsfw":false,"private":false,"publicListed":true,"defaultZeroWidth":false},"images":[{"url":"https://cdn.7tv.app/emote/aaaaaaaaaaaaaaaaaaaaaaaaaa/2x.webp"}]},
          {"id":"bad","defaultName":"Nope","flags":{"animated":false,"nsfw":true,"private":false,"publicListed":true},"images":[]}
        ]}}}}
        """;
        var page = SevenTvDiscovery.Parse(json);
        _ = Assert.Single(page.Emotes);
        Assert.Equal("meme", page.Emotes[0].Tags[0]);
        Assert.Contains("nsfw", SevenTvDiscovery.RequestBody(DiscoveryMode.Top, 1, new EmoteFilter { Motion = MotionFilter.Still }), StringComparison.Ordinal);
        _ = Assert.Throws<ApiException>(() => SevenTvDiscovery.Parse("""{"errors":[]}"""));
    }
}

public sealed class WatchTests
{
    [Fact]
    public async Task WatchReportsChangesAndReconnects()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"ticket":"t1"}""");
        handler.Enqueue(200, """{"ticket":"t2"}""");
        using var client = ApiTestsClient(handler);
        var (api, _) = client;
        var socket = new FakeConnector();
        socket.Enqueue(["{\"type\":\"watching\"}", "{\"type\":\"changed\"}", "{\"type\":\"error\"}"]);
        socket.Enqueue(["{\"type\":\"watching\"}"]);
        var changes = 0;
        var pauses = 0;
        var watch = new CatalogWatch(api, socket, (_, _) =>
        {
            pauses++;
            return pauses == 1 ? Task.CompletedTask : throw new OperationCanceledException();
        });
        await watch.RunAsync("1", () =>
        {
            changes++;
            return Task.CompletedTask;
        }, CancellationToken.None);
        Assert.Equal(2, changes);
    }

    internal static ApiClientScope ApiTestsClient(ScriptedHandler handler)
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z");
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var sessionHttp = new HttpClient(handler);
        var session = new AuthSession(
            new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback")),
            sessionHttp,
            store,
            new FixedClock(now));
        var apiHttp = new HttpClient(handler);
        return new ApiClientScope(
            new BotgeApi(new Uri("https://botge.example.com/app/v1/"), session, apiHttp),
            session,
            sessionHttp,
            apiHttp);
    }
}

public sealed class ModelTests
{
    [Fact]
    public async Task ShellSelectsTheFirstServer()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"guilds":[{"id":"1","name":"Home","administrator":false},{"id":"2","name":"Alt","administrator":true}]}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var shell = new ShellModel(api);
        await shell.LoadAsync();
        Assert.Equal("1", shell.GuildId);
        shell.SelectGuild("2");
        shell.Section = AppSection.Guess;
        Assert.Equal("Alt", shell.Guild!.Name);
        Assert.Equal(AppSection.Guess, shell.Section);
    }

    [Fact]
    public async Task EmotesSelectionKeepsFailures()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"emotes":[],"canManageEmotes":true,"canComposeDiscovery":false}""");
        handler.Enqueue(200, """[{"emoteId":"a","ok":true,"message":"added"},{"emoteId":"b","ok":false,"message":"full"}]""");
        handler.Enqueue(200, """{"emotes":[],"canManageEmotes":true,"canComposeDiscovery":false}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        using var discoveryHttp = new HttpClient(handler);
        var emotes = new EmotesModel(api, new SevenTvDiscovery(discoveryHttp), "1");
        await emotes.LoadAsync();
        Assert.True(emotes.Toggle("a"));
        Assert.True(emotes.Toggle("b"));
        await emotes.ApplySelectionAsync(EmoteAction.Add);
        Assert.Equal(["b"], emotes.Selected);
        Assert.Contains("full", emotes.Status, StringComparison.Ordinal);
    }

    [Fact]
    public async Task SettingsSaveOnlyDirtyDrafts()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"voice":{"channelId":"1","statusEnabled":false},"channels":[{"id":"1","name":"General"}]}""");
        handler.Enqueue(200, """{"sevenTvSet":null,"allowEveryone":false,"allowedRoles":[],"roles":[]}""");
        handler.Enqueue(200, """{"color":""}""");
        handler.Enqueue(200, """{"voice":{"channelId":"1","statusEnabled":true,"statusEmoji":"hi"},"channels":[{"id":"1","name":"General"}]}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var settings = new ServerSettingsModel(api, "1");
        await settings.LoadAsync();
        Assert.False(settings.IsDirty);
        settings.EditVoice(new VoiceSettings { ChannelId = "1", IsStatusEnabled = true, Status = "hi" });
        Assert.True(settings.IsDirty);
        await settings.SaveAsync();
        Assert.False(settings.IsDirty);
        settings.EditBorder(BorderColor.White);
        settings.Discard();
        Assert.Null(settings.Border);
    }

    [Fact]
    public async Task GuessLimitsTheDraft()
    {
        var handler = new ScriptedHandler();
        handler.Enqueue(200, """{"ticket":"t","userId":"me"}""");
        using var client = WatchTests.ApiTestsClient(handler);
        var (api, _) = client;
        var sockets = new FakeConnector(holdOpen: true);
        sockets.Enqueue(["""{"type":"state","state":{"phase":"round","round":1,"rounds":1,"roundMs":1000,"hint":"ab","players":[]}}"""]);
        var guess = new GuessModel(api, sockets, "1");
        var roomReady = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
        guess.PropertyChanged += (_, args) =>
        {
            if (args.PropertyName == nameof(GuessModel.State) && guess.State is not null)
            {
                _ = roomReady.TrySetResult();
            }
        };
        var room = GameRoomCode.Parse("ABC234")!;
        await guess.JoinAsync(room);
        await roomReady.Task.WaitAsync(TimeSpan.FromSeconds(5));
        guess.Draft = "abcdef";
        Assert.Equal("ab", guess.Draft);
        Assert.True(guess.NeedsLeaveConfirmation);
        await guess.StartAsync();
        await guess.SubmitAsync();
        Assert.Contains(sockets.Sent, static text => text.Contains("start", StringComparison.Ordinal));
        Assert.Contains(sockets.Sent, static text => text.Contains("\"guess\"", StringComparison.Ordinal));
        await guess.LeaveAsync();
        Assert.Null(guess.Room);
    }
}

internal sealed class ApiClientScope(
    BotgeApi api,
    AuthSession session,
    HttpClient sessionHttp,
    HttpClient apiHttp) : IDisposable
{
    public BotgeApi Api => api;

    public AuthSession Session => session;

    public void Deconstruct(out BotgeApi apiValue, out AuthSession sessionValue)
    {
        apiValue = api;
        sessionValue = session;
    }

    public void Dispose()
    {
        session.Dispose();
        sessionHttp.Dispose();
        apiHttp.Dispose();
    }
}

/// <summary>Keeps secrets in memory; refuses writes or deletes while told to, like a locked file.</summary>
internal sealed class FlakyStore : ISecretStore
{
    private readonly MemorySecretStore _memory = new();

    public bool FailsWrites { get; set; }

    public bool FailsDeletes { get; set; }

    public byte[]? Read(string key) => _memory.Read(key);

    public void Write(string key, byte[] value)
    {
        if (FailsWrites)
        {
            throw new IOException("The store is full.");
        }

        // The session clears its buffer after writing, so keep a copy.
        _memory.Write(key, [.. value]);
    }

    public void Delete(string key)
    {
        if (FailsDeletes)
        {
            throw new IOException("The store is locked.");
        }

        _memory.Delete(key);
    }
}

internal sealed class FixedClock(DateTimeOffset now) : TimeProvider
{
    public DateTimeOffset Now { get; set; } = now;

    public override DateTimeOffset GetUtcNow() => Now;
}

internal sealed record RecordedRequest(HttpMethod Method, Uri Uri, string? Authorization, string? Body);

internal sealed class ScriptedHandler : HttpMessageHandler
{
    private readonly Queue<Func<HttpResponseMessage>> _responses = new();

    public List<RecordedRequest> Requests { get; } = [];

    public void Enqueue(int status, string body) =>
        _responses.Enqueue(() => new HttpResponseMessage((HttpStatusCode)status)
        {
            Content = new StringContent(body, Encoding.UTF8, "application/json"),
        });

    public void EnqueueThrow() =>
        _responses.Enqueue(static () => throw new HttpRequestException("down"));

    protected override async Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellationToken)
    {
        var body = request.Content is null ? null : await request.Content.ReadAsStringAsync(cancellationToken).ConfigureAwait(false);
        Requests.Add(new RecordedRequest(request.Method, request.RequestUri!, request.Headers.Authorization?.ToString(), body));
        return _responses.Count == 0 ? new HttpResponseMessage(HttpStatusCode.NotFound) : _responses.Dequeue()();
    }
}

internal sealed class FakeConnector(bool holdOpen = false) : ISocketConnector
{
    private readonly Queue<string[]> _scripts = new();

    public List<string> Sent { get; } = [];

    public void Enqueue(string[] messages) => _scripts.Enqueue(messages);

    public IMessageSocket Connect(Uri url) => new FakeSocket(_scripts.Dequeue(), Sent, holdOpen);

    private sealed class FakeSocket(string[] messages, List<string> sent, bool holdOpen) : IMessageSocket
    {
        private readonly TaskCompletionSource _closed = new(TaskCreationOptions.RunContinuationsAsynchronously);

        public ValueTask SendAsync(string text, CancellationToken cancellationToken)
        {
            sent.Add(text);
            return ValueTask.CompletedTask;
        }

        public async IAsyncEnumerable<string> ReceiveAsync([EnumeratorCancellation] CancellationToken cancellationToken)
        {
            foreach (var message in messages)
            {
                cancellationToken.ThrowIfCancellationRequested();
                yield return message;
                await Task.Yield();
            }

            if (holdOpen)
            {
                try
                {
                    await _closed.Task.WaitAsync(cancellationToken).ConfigureAwait(false);
                }
                catch (OperationCanceledException)
                {
                    // Closed or cancelled on leave.
                }
            }
        }

        public ValueTask DisposeAsync()
        {
            _ = _closed.TrySetResult();
            return ValueTask.CompletedTask;
        }
    }
}
