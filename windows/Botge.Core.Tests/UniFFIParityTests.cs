using System.Net;
using System.Text;
using System.Text.Json;
using Xunit;
using Ffi = uniffi.botge_client_uniffi;

namespace Botge.Core.Tests;

public sealed class UniFfiParityTests
{
    [Fact]
    public void WireFixtures372RoundTripThroughUniFfiAndCore()
    {
        var guilds = Ffi.BotgeClientUniffiMethods.ParseGuildsResponse(ReadFixture("wire", "guilds.json"));
        Assert.NotEmpty(guilds.Guilds);
        Assert.Equal("cdn.discordapp.com", CoreBridge.FromFfi(guilds.Guilds[0]).SafeIconUrl?.Host);

        var catalog = Ffi.BotgeClientUniffiMethods.ParseCatalogPage(ReadFixture("wire", "catalog-page.json"));
        var mappedCatalog = CoreBridge.FromFfi(catalog);
        Assert.Equal(2, mappedCatalog.Emotes.Count);
        Assert.True(mappedCatalog.CanManageEmotes);
        Assert.False(mappedCatalog.CanComposeDiscovery);

        var strictChanges = Ffi.BotgeClientUniffiMethods.ParseEmoteChangesStrict(ReadFixture("wire", "emote-changes.json"));
        Assert.Equal(2, strictChanges.Length);
        var requested = strictChanges.Select(static c => c.EmoteId).ToArray();
        var parsedChanges = Ffi.BotgeClientUniffiMethods.ParseEmoteChanges(
            ReadFixture("wire", "emote-changes.json"),
            requested);
        _ = Assert.Single(parsedChanges.Succeeded);
        Assert.Equal("That name is already used.", parsedChanges.Failure);

        var voice = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseVoiceSettingsResponse(ReadFixture("wire", "voice-settings.json")));
        Assert.Equal("123456789012345678", voice.Settings.ChannelId);
        Assert.Equal("🌴", voice.Settings.Status);

        var policy = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseEmoteSettingsResponse(ReadFixture("wire", "emote-settings.json")));
        Assert.Equal("0123456789abcdef01234567", policy.Policy.SevenTvSet);
        Assert.Equal(2, policy.Roles.Count);

        Assert.Equal("FF7700", Ffi.BotgeClientUniffiMethods.ParseBorderResponse(ReadFixture("wire", "border-color.json")).Color);
        Assert.Equal("", Ffi.BotgeClientUniffiMethods.ParseBorderResponse(ReadFixture("wire", "border-cleared.json")).Color);

        var history = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseCatalogHistoryResponse(ReadFixture("wire", "catalog-history.json")));
        Assert.Equal(4ul, history.CurrentRevision);
        Assert.Equal("restored", history.Revisions[0].Edit.Type);
        Assert.Equal("settings", history.Revisions[1].Edit.Type);
        Assert.Equal("removed", history.Revisions[2].Edit.Type);
        Assert.Equal("added", history.Revisions[3].Edit.Type);
        Assert.Equal("baseline", history.Revisions[4].Edit.Type);
        var unknownHistory = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseCatalogHistoryResponse(
                """{"currentRevision":1,"revisions":[{"revision":1,"recordedAt":1,"actorId":null,"edit":{"type":"future"}}]}"""));
        Assert.Equal("unknown", unknownHistory.Revisions[0].Edit.Type);

        var preview = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseCatalogPreview(ReadFixture("wire", "catalog-preview.json")));
        Assert.True(preview.HasChanges);
        Assert.Equal(
            5ul,
            Ffi.BotgeClientUniffiMethods.ParseRestoredCatalogResponse(ReadFixture("wire", "catalog-restored.json"))
                .CurrentRevision);

        Assert.Equal(
            "golden-watch-ticket",
            Ffi.BotgeClientUniffiMethods.ParseWatchTicket(ReadFixture("wire", "watch-ticket.json")).Ticket);
        _ = Assert.IsType<Ffi.WatchEvent.Watching>(
            Ffi.BotgeClientUniffiMethods.ParseWatchEvent(ReadFixture("wire", "watch-watching.json")));
        _ = Assert.IsType<Ffi.WatchEvent.Changed>(
            Ffi.BotgeClientUniffiMethods.ParseWatchEvent(ReadFixture("wire", "watch-changed.json")));
        _ = Assert.IsType<Ffi.WatchEvent.Error>(
            Ffi.BotgeClientUniffiMethods.ParseWatchEvent(ReadFixture("wire", "watch-error.json")));

        var gameTicket = CoreBridge.FromFfi(
            Ffi.BotgeClientUniffiMethods.ParseGameTicket(ReadFixture("wire", "game-ticket.json")));
        Assert.Equal("golden-game-ticket", gameTicket.Ticket);
        Assert.Equal("42", gameTicket.UserId);

        _ = Assert.IsType<GameMessage.RoomState>(GameMessage.Parse(ReadFixture("wire", "game-lobby.json")));
        _ = Assert.IsType<GameMessage.RoomState>(GameMessage.Parse(ReadFixture("wire", "game-round.json")));
        _ = Assert.IsType<GameMessage.RoomState>(GameMessage.Parse(ReadFixture("wire", "game-reveal.json")));
        _ = Assert.IsType<GameMessage.WrongGuess>(GameMessage.Parse(ReadFixture("wire", "game-wrong.json")));
        _ = Assert.IsType<GameMessage.RoomError>(GameMessage.Parse(ReadFixture("wire", "game-error.json")));
    }

    [Fact]
    public void ValidationParityVectorsMatchAcrossUniFfiAndCore()
    {
        using var doc = JsonDocument.Parse(ReadFixture("parity", "validation-vectors.json"));
        var root = doc.RootElement;

        foreach (var item in root.GetProperty("sevenTvIds").EnumerateArray())
        {
            var id = item.GetProperty("id").GetString()!;
            var valid = item.GetProperty("valid").GetBoolean();
            Assert.Equal(valid, Ffi.BotgeClientUniffiMethods.IsValidSeventvId(id));
            Assert.Equal(valid, SevenTvId.IsValid(id));
        }

        foreach (var item in root.GetProperty("sevenTvUrls").EnumerateArray())
        {
            var url = item.GetProperty("url").GetString()!;
            var expected = item.GetProperty("expectedId").GetString();
            Assert.Equal(expected, Ffi.BotgeClientUniffiMethods.ParseSeventvEmoteUrl(url));
        }

        foreach (var item in root.GetProperty("snowflakes").EnumerateArray())
        {
            var raw = item.GetProperty("raw").GetString()!;
            var valid = item.GetProperty("valid").GetBoolean();
            var trimmed = item.GetProperty("trimmed").GetString();
            if (valid)
            {
                Assert.Equal(trimmed, Ffi.BotgeClientUniffiMethods.ValidateSnowflake(raw, "guild ID"));
                Assert.True(AppConfiguration.IsSnowflake(trimmed!));
            }
            else
            {
                _ = Assert.Throws<Ffi.BotgeCoreException.Validation>(() =>
                    Ffi.BotgeClientUniffiMethods.ValidateSnowflake(raw, "guild ID"));
            }
        }

        AssertServerUrlVectors(root.GetProperty("serverUrls"));
        AssertBorderAndTokenVectors(root);
        AssertCdnAndRoomAndGuessLimitVectors(root);
    }

    [Fact]
    public void OAuthParityTracesMatchAcrossUniFfiAndCore()
    {
        using var doc = JsonDocument.Parse(ReadFixture("parity", "oauth-traces.json"));
        var root = doc.RootElement;

        foreach (var item in root.GetProperty("tokenResponses").EnumerateArray())
        {
            var status = (ushort)item.GetProperty("status").GetUInt32();
            var body = item.GetProperty("body").GetString()!;
            var nowSecs = item.GetProperty("nowSecs").GetUInt64();
            var expected = item.GetProperty("expected");
            if (expected.GetProperty("kind").GetString() == "ok")
            {
                var tokens = Ffi.BotgeClientUniffiMethods.ParseDiscordTokenResponse(status, body, nowSecs);
                Assert.Equal(expected.GetProperty("accessToken").GetString(), tokens.AccessToken);
                Assert.Equal(expected.GetProperty("refreshToken").GetString(), tokens.RefreshToken);
                Assert.Equal(expected.GetProperty("expiresAt").GetUInt64(), tokens.ExpiresAt);
                Assert.Equal(expected.GetProperty("scope").GetString(), tokens.Scope);
            }
            else
            {
                var ex = Assert.Throws<Ffi.BotgeCoreException.Token>(() =>
                    Ffi.BotgeClientUniffiMethods.ParseDiscordTokenResponse(status, body, nowSecs));
                var expectedKind = expected.GetProperty("error").GetString() switch
                {
                    "rejected" => Ffi.TokenErrorKind.Rejected,
                    "rate_limited" => Ffi.TokenErrorKind.RateLimited,
                    "unavailable" => Ffi.TokenErrorKind.Unavailable,
                    _ => Ffi.TokenErrorKind.Malformed,
                };
                Assert.Equal(expectedKind, ex.kind);
            }
        }

        foreach (var item in root.GetProperty("activityTokens").EnumerateArray())
        {
            var status = (ushort)item.GetProperty("status").GetUInt32();
            var body = item.GetProperty("body").GetString()!;
            var nowMs = item.GetProperty("nowMs").GetUInt64();
            var expected = item.GetProperty("expected");
            if (expected.GetProperty("kind").GetString() == "ok")
            {
                var token = Ffi.BotgeClientUniffiMethods.ParseActivityAccessToken(status, body, nowMs);
                Assert.Equal(expected.GetProperty("value").GetString(), token.Value);
                Assert.Equal(expected.GetProperty("expiresAtMs").GetUInt64(), token.ExpiresAtMs);
            }
            else
            {
                var ex = Assert.Throws<Ffi.BotgeCoreException.Api>(() =>
                    Ffi.BotgeClientUniffiMethods.ParseActivityAccessToken(status, body, nowMs));
                var expectedKind = expected.GetProperty("errorKind").GetString() switch
                {
                    "oauth_expired" => Ffi.ApiErrorKind.OAuthExpired,
                    _ => Ffi.ApiErrorKind.Malformed,
                };
                Assert.Equal(expectedKind, ex.kind);
            }
        }

        foreach (var item in root.GetProperty("callbacks").EnumerateArray())
        {
            var redirectUrl = item.GetProperty("redirectUrl").GetString()!;
            var expectedState = item.GetProperty("expectedState").GetString()!;
            var expected = item.GetProperty("expected");
            if (expected.GetProperty("kind").GetString() == "ok")
            {
                Assert.Equal(
                    expected.GetProperty("code").GetString(),
                    Ffi.BotgeClientUniffiMethods.ValidateOauthCallback(redirectUrl, expectedState));
            }
            else
            {
                var ex = Assert.Throws<Ffi.BotgeCoreException.OAuthCallback>(() =>
                    Ffi.BotgeClientUniffiMethods.ValidateOauthCallback(redirectUrl, expectedState));
                var expectedKind = expected.GetProperty("error").GetString() switch
                {
                    "state_mismatch" => Ffi.OAuthCallbackErrorKind.StateMismatch,
                    "denied" => Ffi.OAuthCallbackErrorKind.Denied,
                    "missing_code" => Ffi.OAuthCallbackErrorKind.MissingCode,
                    _ => Ffi.OAuthCallbackErrorKind.InvalidUrl,
                };
                Assert.Equal(expectedKind, ex.kind);
            }
        }

        foreach (var trace in root.GetProperty("sessionTraces").EnumerateArray())
        {
            RunOAuthSessionTrace(trace);
        }
    }

    [Fact]
    public void CatalogSyncParityTracesMatchAcrossWatchSyncAndDiscoveryCache()
    {
        using var doc = JsonDocument.Parse(ReadFixture("parity", "catalog-sync-traces.json"));
        var root = doc.RootElement;

        foreach (var trace in root.GetProperty("watchTraces").EnumerateArray())
        {
            RunWatchTrace(trace);
        }

        foreach (var trace in root.GetProperty("syncTraces").EnumerateArray())
        {
            RunSyncTrace(trace);
        }

        foreach (var trace in root.GetProperty("discoveryCacheTraces").EnumerateArray())
        {
            RunDiscoveryCacheTrace(trace);
        }
    }

    [Fact]
    public void GuessParityTracesMatchAcrossSnapshotChecksAndSessions()
    {
        using var doc = JsonDocument.Parse(ReadFixture("parity", "guess-traces.json"));
        var root = doc.RootElement;

        foreach (var check in root.GetProperty("snapshotChecks").EnumerateArray())
        {
            var json = $"{{\"type\":\"state\",\"state\":{check.GetProperty("snapshot").GetRawText()}}}";
            var msg = Assert.IsType<Ffi.GameMessage.State>(Ffi.BotgeClientUniffiMethods.ParseGameMessage(json));
            var snapshot = msg.StateValue;
            var coreState = CoreBridge.FromFfi(snapshot);
            var userId = check.GetProperty("userId").GetString()!;

            var expectedPlaying = check.GetProperty("expectedIsPlaying").GetBoolean();
            Assert.Equal(expectedPlaying, Ffi.BotgeClientUniffiMethods.GameSnapshotIsPlaying(snapshot));
            Assert.Equal(expectedPlaying, coreState.IsPlaying);

            var expectedResultKind = check.GetProperty("expectedMatchResult").GetProperty("kind").GetString();
            var ffiResult = Ffi.BotgeClientUniffiMethods.GameSnapshotMatchResult(snapshot);
            switch (expectedResultKind)
            {
                case "tie":
                    _ = Assert.IsType<Ffi.MatchResult.Tie>(ffiResult);
                    _ = Assert.IsType<MatchResult.Tie>(coreState.Result);
                    break;
                case "won":
                    var winnerId = check.GetProperty("expectedMatchResult").GetProperty("player_id").GetString()!;
                    var ffiWon = Assert.IsType<Ffi.MatchResult.Won>(ffiResult);
                    Assert.Equal(winnerId, ffiWon.PlayerId);
                    var coreWon = Assert.IsType<MatchResult.Won>(coreState.Result);
                    Assert.Equal(winnerId, coreWon.PlayerId);
                    break;
                default:
                    _ = Assert.IsType<Ffi.MatchResult.NobodyScored>(ffiResult);
                    _ = Assert.IsType<MatchResult.NobodyScored>(coreState.Result);
                    break;
            }

            var expectedRank = check.GetProperty("expectedRank").ValueKind == JsonValueKind.Null
                ? (int?)null
                : check.GetProperty("expectedRank").GetInt32();
            Assert.Equal(expectedRank, coreState.Rank(userId));

            var rem = check.GetProperty("blurRemainingSecs").GetDouble();
            var len = check.GetProperty("blurLengthSecs").GetDouble();
            var expectedBlur = check.GetProperty("expectedBlur").GetDouble();
            Assert.Equal(expectedBlur, Ffi.BotgeClientUniffiMethods.GameSnapshotBlurRadius(rem, len), 6);
            Assert.Equal(expectedBlur, GameState.Blur(rem, len), 6);
        }

        foreach (var trace in root.GetProperty("sessionTraces").EnumerateArray())
        {
            RunGuessSessionTrace(trace);
        }
    }

    [Fact]
    public void CoreBridgeHandlesErrorAndModelEdgeCases()
    {
        var apiError = CoreBridge.ToApiException(new Ffi.BotgeCoreException.Api(Ffi.ApiErrorKind.Conflict, "conflict"));
        Assert.Equal(ApiFailure.Rejected, apiError.Failure);
        Assert.Equal("conflict", apiError.Detail);

        Assert.Equal(ApiFailure.Busy, CoreBridge.ToApiFailure(Ffi.ApiErrorKind.RateLimited));
        Assert.Equal(ApiFailure.Network, CoreBridge.ToApiFailure(Ffi.ApiErrorKind.Network));
        Assert.Equal(ApiFailure.Malformed, CoreBridge.ToApiFailure(Ffi.ApiErrorKind.Malformed));
        Assert.Equal(
            ApiFailure.Malformed,
            CoreBridge.ToApiException(new Ffi.BotgeCoreException.Malformed("bad json")).Failure);
        Assert.Equal(
            ApiFailure.Rejected,
            CoreBridge.ToApiException(new Ffi.BotgeCoreException.Validation("bad input")).Failure);

        Assert.Equal(
            LoginFailure.Network,
            CoreBridge.ToLoginException(new Ffi.BotgeCoreException.Token(Ffi.TokenErrorKind.Unavailable, "down"))
                .Failure);
        Assert.Equal(
            LoginFailure.Network,
            CoreBridge.ToLoginException(new Ffi.BotgeCoreException.Token(Ffi.TokenErrorKind.RateLimited, "slow"))
                .Failure);
        Assert.Equal(
            LoginFailure.Malformed,
            CoreBridge.ToLoginException(new Ffi.BotgeCoreException.OAuthCallback(
                Ffi.OAuthCallbackErrorKind.MissingCode,
                "missing")).Failure);
        Assert.Equal(
            LoginFailure.Denied,
            CoreBridge.ToLoginException(new Ffi.BotgeCoreException.OAuthCallback(
                Ffi.OAuthCallbackErrorKind.Denied,
                "custom")).Failure);

        var tokens = DiscordOAuth.Tokens(
            200,
            """{"access_token":"a","expires_in":3600,"token_type":"Bearer"}""",
            DateTimeOffset.UnixEpoch.AddSeconds(-4000));
        Assert.Equal("a", tokens.AccessToken);
        Assert.True(tokens.IsExpiring(DateTimeOffset.UnixEpoch));

        var preEpoch = new OAuthTokens("a", "r", DateTimeOffset.UnixEpoch.AddSeconds(10), "identify");
        Assert.False(preEpoch.IsExpiring(DateTimeOffset.UnixEpoch.AddSeconds(-100)));
        Assert.True(preEpoch.IsExpiring(DateTimeOffset.UnixEpoch.AddSeconds(-5)));

        Assert.Equal(
            "wss://botge.example.com/app/v1/catalog/ws",
            Ffi.BotgeClientUniffiMethods.WatchWsUrl("https://botge.example.com/"));
        Assert.Equal(
            "wss://botge.example.com/app/v1/game/ws",
            Ffi.BotgeClientUniffiMethods.SocketWsUrl("https://botge.example.com/app/v1", "game/ws"));
        Assert.Equal(1000ul, Ffi.BotgeClientUniffiMethods.ReconnectDelayMs(0, 3));
        Assert.Null(Ffi.BotgeClientUniffiMethods.ReconnectDelayMs(0, 0));

        var loadAvif = EmoteImages.LoadPath("/7tv-cdn/emote/abc/2x.avif?v=1", isAnimated: false);
        Assert.Equal("/7tv-cdn/emote/abc/2x.png?v=1", loadAvif);
        Assert.Equal(
            "/7tv-cdn/emote/abc/2x.gif",
            EmoteImages.LoadPath("/7tv-cdn/emote/abc/2x.avif", isAnimated: true));
        Assert.Equal(
            "/7tv-cdn/noext",
            EmoteImages.LoadPath("/7tv-cdn/noext", isAnimated: false).Replace(".png", "", StringComparison.Ordinal));
        Assert.Equal(
            "https://cdn.7tv.app/emote/abc/2x.webp",
            EmoteImages.RequestUrl("/7tv-cdn/emote/abc/2x.webp")?.AbsoluteUri);

        Assert.Equal(ApiFailure.SignedOut, new ApiException(401, "auth").Failure);
        Assert.Equal(ApiFailure.PermissionDenied, new ApiException(403, "perm").Failure);
        Assert.Equal(ApiFailure.NotFound, new ApiException(404, "missing").Failure);
        Assert.Equal(ApiFailure.Busy, new ApiException(429, "rate").Failure);
        Assert.Equal(ApiFailure.Busy, new ApiException(503, "busy").Failure);
        Assert.Equal(ApiFailure.Rejected, new ApiException(400, "bad").Failure);
        Assert.Equal(ApiFailure.Unavailable, new ApiException(500, "down").Failure);

        var emoteWithTags = new CatalogEmote
        {
            Name = "Cat",
            Source = EmoteSource.SevenTv,
            Image = "/7tv-cdn/emote/abc/2x.webp",
            IsAnimated = false,
            Tags = ["7TV", "meme", "meme"],
        };
        Assert.Equal(["7TV", "Static", "Regular", "meme"], emoteWithTags.FilterTags);
        var overlayEmote = emoteWithTags with { IsOverlay = true, IsAdded = true };
        Assert.Contains("Overlaying", overlayEmote.FilterTags);
        Assert.Contains("Added", overlayEmote.FilterTags);

        var badGuildIcon = CoreBridge.FromFfi(new Ffi.SharedGuild("1", "G", "not-a-uri", false));
        Assert.Null(badGuildIcon.Icon);

        // Verify GameState -> FFI -> GameState round-trip for all phases.
        foreach (var phase in Enum.GetValues<GamePhase>())
        {
            var original = new GameState
            {
                Phase = phase,
                Round = 1,
                Rounds = 3,
                RoundMilliseconds = 20_000,
                RemainingMilliseconds = 5_000,
                Image = "tok",
                Hint = "___",
                Answer = "KEKW",
                Winner = "42",
                Points = 3,
                Players = [new GameScore("42", 10)],
                Guesses = [new GameGuess("7", "pepe")],
                Notice = "note",
            };
            var roundTripped = CoreBridge.FromFfi(CoreBridge.ToFfi(original));
            Assert.Equal(phase, roundTripped.Phase);
            Assert.Equal(original.Round, roundTripped.Round);
            Assert.Equal(original.Winner, roundTripped.Winner);
        }
    }

    [Fact]
    public async Task CoreBridgeSessionApiWatchAndGuessEdgeCasesAsync()
    {
        var now = DateTimeOffset.Parse("2026-01-01T00:00:00Z", System.Globalization.CultureInfo.InvariantCulture);
        var oauth = new DiscordOAuth("12345678901234567", new Uri("http://127.0.0.1:4317/callback"));

        // Non-rejected 500 renewal failure keeps the user signed in.
        var store = new MemorySecretStore();
        store.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        var handler500 = new ScriptedHandler();
        handler500.Enqueue(500, "{}");
        using (var http500 = new HttpClient(handler500))
        using (var session500 = new AuthSession(oauth, http500, store, new FixedClock(now)))
        {
            var err = await Assert.ThrowsAsync<LoginException>(() => session500.RenewAsync());
            Assert.Equal(LoginFailure.Network, err.Failure);
            Assert.True(session500.IsSignedIn);
        }

        // ExchangeAsync IOException / timeout and SignOutAsync revocation failures.
        using (var ioHttp = new HttpClient(new ThrowingHttpHandler(static () => new IOException("io"))))
        using (var ioSession = new AuthSession(oauth, ioHttp, new MemorySecretStore(), new FixedClock(now)))
        {
            Assert.Equal(
                LoginFailure.Network,
                (await Assert.ThrowsAsync<LoginException>(() =>
                    ioSession.SignInAsync("code", Pkce.FromVerifier("verifier")))).Failure);
        }

        using (var timeoutHttp = new HttpClient(new ThrowingHttpHandler(static () => new TaskCanceledException("to"))))
        using (var timeoutSession = new AuthSession(oauth, timeoutHttp, new MemorySecretStore(), new FixedClock(now)))
        {
            Assert.Equal(
                LoginFailure.Network,
                (await Assert.ThrowsAsync<LoginException>(() =>
                    timeoutSession.SignInAsync("code", Pkce.FromVerifier("verifier")))).Failure);
        }

        var revokeStore = new MemorySecretStore();
        revokeStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        using (var revokeTimeoutHttp = new HttpClient(
            new ThrowingHttpHandler(static () => new TaskCanceledException("to"))))
        using (var revokeSession = new AuthSession(oauth, revokeTimeoutHttp, revokeStore, new FixedClock(now)))
        {
            await revokeSession.SignOutAsync();
            Assert.False(revokeSession.IsSignedIn);
        }

        var revokeNetStore = new MemorySecretStore();
        revokeNetStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        using (var revokeNetHttp = new HttpClient(
            new ThrowingHttpHandler(static () => new HttpRequestException("net"))))
        using (var revokeNetSession = new AuthSession(oauth, revokeNetHttp, revokeNetStore, new FixedClock(now)))
        {
            await revokeNetSession.SignOutAsync();
            Assert.False(revokeNetSession.IsSignedIn);
        }

        // BotgeApi 503 -> Busy, 401 non-string code -> SignedOut, IOException -> Network.
        var apiHandler = new ScriptedHandler();
        apiHandler.Enqueue(503, """{"message":"busy"}""");
        apiHandler.Enqueue(401, """{"code":123}""");
        using (var scope = WatchTests.ApiTestsClient(apiHandler))
        {
            Assert.Equal(
                ApiFailure.Busy,
                (await Assert.ThrowsAsync<ApiException>(() => scope.Api.GuildsAsync())).Failure);
            Assert.Equal(
                ApiFailure.SignedOut,
                (await Assert.ThrowsAsync<ApiException>(() => scope.Api.GuildsAsync())).Failure);
        }

        var ioStore = new MemorySecretStore();
        ioStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
            $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
        using (var sHttp = new HttpClient(new ScriptedHandler()))
        using (var s = new AuthSession(oauth, sHttp, ioStore, new FixedClock(now)))
        using (var ioApiHttp = new HttpClient(new ThrowingHttpHandler(static () => new IOException("eof"))))
        {
            var ioApi = new BotgeApi(new Uri("https://botge.example.com/app/v1/"), s, ioApiHttp);
            Assert.Equal(
                ApiFailure.Network,
                (await Assert.ThrowsAsync<ApiException>(() => ioApi.GuildsAsync())).Failure);
        }

        // CatalogWatch transient ticket failure + timeout + GuessModel JoinFailed + EmotesModel Dispose.
        var watchHandler = new ScriptedHandler();
        watchHandler.Enqueue(500, """{"message":"retry"}""");
        using (var watchScope = WatchTests.ApiTestsClient(watchHandler))
        {
            var pauses = 0;
            var watch = new CatalogWatch(watchScope.Api, new FakeConnector(), (_, _) =>
            {
                pauses++;
                return pauses == 1 ? Task.CompletedTask : throw new OperationCanceledException();
            });
            await watch.RunAsync("1", static () => Task.CompletedTask, CancellationToken.None);
            Assert.Equal(2, pauses);
        }

        using (var watchTimeoutHttp = new HttpClient(
            new ThrowingHttpHandler(static () => new TaskCanceledException("to"))))
        {
            var sStore = new MemorySecretStore();
            sStore.Write(AuthSession.TokenKey, Encoding.UTF8.GetBytes(
                $$"""{"AccessToken":"a","RefreshToken":"r","ExpiresAt":"{{now.AddHours(1):O}}","Scope":"identify"}"""));
            using var sHttp = new HttpClient(new ScriptedHandler());
            using var s = new AuthSession(oauth, sHttp, sStore, new FixedClock(now));
            var toApi = new BotgeApi(new Uri("https://botge.example.com/app/v1/"), s, watchTimeoutHttp);
            var toWatch = new CatalogWatch(toApi, new FakeConnector(), (_, _) => throw new OperationCanceledException());
            await toWatch.RunAsync("1", static () => Task.CompletedTask, CancellationToken.None);
        }

        var failJoinHandler = new ScriptedHandler();
        failJoinHandler.Enqueue(500, """{"message":"boom"}""");
        using var joinScope = WatchTests.ApiTestsClient(failJoinHandler);
        await using var guess = new GuessModel(joinScope.Api, new FakeConnector(), "1");
        _ = await Assert.ThrowsAsync<ApiException>(() => guess.JoinAsync(GameRoomCode.Parse("ABC234")!));
        Assert.Equal("boom", guess.Notice);

        using var dHttp = new HttpClient(new ScriptedHandler());
        using var emotes = new EmotesModel(joinScope.Api, new SevenTvDiscovery(dHttp), "1");
        Assert.Empty(emotes.Selected);
    }

    private static void AssertServerUrlVectors(JsonElement serverUrls)
    {
        foreach (var item in serverUrls.GetProperty("strict").EnumerateArray())
        {
            var raw = item.GetProperty("raw").GetString()!;
            var expected = item.GetProperty("expected").GetString();
            if (expected is not null)
            {
                Assert.Equal(
                    expected,
                    Ffi.BotgeClientUniffiMethods.NormalizeApiBaseUrl(raw, Ffi.ServerUrlPolicy.Strict).BaseUrl);
            }
            else
            {
                _ = Assert.Throws<Ffi.BotgeCoreException.Validation>(() =>
                    Ffi.BotgeClientUniffiMethods.NormalizeApiBaseUrl(raw, Ffi.ServerUrlPolicy.Strict));
            }
        }

        foreach (var item in serverUrls.GetProperty("extension").EnumerateArray())
        {
            var raw = item.GetProperty("raw").GetString()!;
            var expected = item.GetProperty("expected");
            if (expected.ValueKind == JsonValueKind.Null)
            {
                _ = Assert.Throws<Ffi.BotgeCoreException.Validation>(() =>
                    Ffi.BotgeClientUniffiMethods.NormalizeApiBaseUrl(raw, Ffi.ServerUrlPolicy.ExtensionUserInput));
            }
            else
            {
                var normalized = Ffi.BotgeClientUniffiMethods.NormalizeApiBaseUrl(
                    raw,
                    Ffi.ServerUrlPolicy.ExtensionUserInput);
                Assert.Equal(expected.GetProperty("baseUrl").GetString(), normalized.BaseUrl);
                Assert.Equal(expected.GetProperty("originPattern").GetString(), normalized.OriginPattern);
            }
        }
    }

    private static void AssertBorderAndTokenVectors(JsonElement root)
    {
        foreach (var item in root.GetProperty("borderHexes").EnumerateArray())
        {
            var raw = item.GetProperty("raw").GetString()!;
            var expected = item.GetProperty("expected").GetString();
            var cssHex = item.GetProperty("cssHex").GetString();
            if (expected is not null)
            {
                Assert.Equal(expected, Ffi.BotgeClientUniffiMethods.NormalizeBorderHex(raw));
                var parsed = BorderColor.Parse(raw);
                if (expected.Length == 0)
                {
                    Assert.Null(parsed);
                }
                else
                {
                    Assert.Equal(expected, parsed?.Hex);
                }
            }
            else
            {
                _ = Assert.Throws<Ffi.BotgeCoreException.Validation>(() =>
                    Ffi.BotgeClientUniffiMethods.NormalizeBorderHex(raw));
                Assert.Null(BorderColor.Parse(raw));
            }

            Assert.Equal(cssHex, Ffi.BotgeClientUniffiMethods.BorderCssHex(raw));
        }

        foreach (var item in root.GetProperty("bearerTokens").EnumerateArray())
        {
            Assert.Equal(
                item.GetProperty("valid").GetBoolean(),
                Ffi.BotgeClientUniffiMethods.IsValidBearerToken(item.GetProperty("raw").GetString()!));
        }

        foreach (var item in root.GetProperty("composeTokens").EnumerateArray())
        {
            var token = item.GetProperty("token").GetString()!;
            var valid = item.GetProperty("valid").GetBoolean();
            Assert.Equal(valid, Ffi.BotgeClientUniffiMethods.IsComposeToken(token));
            Assert.Equal(valid, Composition.IsComposeToken(token));
        }

        foreach (var item in root.GetProperty("gameImageTokens").EnumerateArray())
        {
            var token = item.GetProperty("token").GetString()!;
            var valid = item.GetProperty("valid").GetBoolean();
            Assert.Equal(valid, Ffi.BotgeClientUniffiMethods.IsValidGameImageToken(token));
        }
    }

    private static void AssertCdnAndRoomAndGuessLimitVectors(JsonElement root)
    {
        var cdn = root.GetProperty("cdnUrls");
        foreach (var (key, policy) in new (string Key, Ffi.CdnUrlPolicy Policy)[]
        {
            ("preserveExtension", Ffi.CdnUrlPolicy.PreserveExtension),
            ("forceGifOrPng", Ffi.CdnUrlPolicy.ForceGifOrPng),
        })
        {
            foreach (var item in cdn.GetProperty(key).EnumerateArray())
            {
                var path = item.GetProperty("path").GetString()!;
                var animated = item.GetProperty("animated").GetBoolean();
                var expected = item.GetProperty("expected").GetString();
                Assert.Equal(expected, Ffi.BotgeClientUniffiMethods.ResolveCdnImageUrl(path, policy, animated));
            }
        }

        var roomCodes = root.GetProperty("roomCodes");
        foreach (var item in roomCodes.GetProperty("parse").EnumerateArray())
        {
            var raw = item.GetProperty("raw").GetString()!;
            var expectedCode = item.GetProperty("code").GetString();
            var expectedInstance = item.GetProperty("instanceId").GetString();
            var ffiParsed = Ffi.BotgeClientUniffiMethods.ParseGameRoomCode(raw);
            var coreParsed = GameRoomCode.Parse(raw);
            Assert.Equal(expectedCode, ffiParsed?.Code);
            Assert.Equal(expectedInstance, ffiParsed?.InstanceId);
            Assert.Equal(expectedCode, coreParsed?.Code);
            Assert.Equal(expectedInstance, coreParsed?.InstanceId);
        }

        foreach (var item in roomCodes.GetProperty("fromBytes").EnumerateArray())
        {
            var bytes = item.GetProperty("bytes").EnumerateArray().Select(static b => b.GetByte()).ToArray();
            var info = Ffi.BotgeClientUniffiMethods.RoomCodeFromRandomBytes(bytes);
            Assert.Equal(item.GetProperty("code").GetString(), info.Code);
            Assert.Equal(item.GetProperty("instanceId").GetString(), info.InstanceId);
        }

        foreach (var item in root.GetProperty("guessLimits").EnumerateArray())
        {
            var phase = item.GetProperty("phase").GetString() == "round" ? GamePhase.Round : GamePhase.Reveal;
            var hint = item.GetProperty("hint").GetString();
            var typed = item.GetProperty("typed").GetString()!;
            var expected = item.GetProperty("expected").GetString()!;
            var formattedHint = item.GetProperty("formattedHint").GetString()!;

            var state = new GameState { Phase = phase, Hint = hint };
            Assert.Equal(expected, state.LimitedGuess(typed));
            Assert.Equal(formattedHint, GameState.FormatHintSlots(hint));
        }
    }

    private static void RunOAuthSessionTrace(JsonElement trace)
    {
        using var session = new Ffi.AuthSessionHandle(30);
        Assert.False(session.IsSignedIn());
        foreach (var step in trace.GetProperty("steps").EnumerateArray())
        {
            switch (step.GetProperty("op").GetString())
            {
                case "signIn":
                    session.SignIn(new Ffi.OAuthTokens(
                        step.GetProperty("accessToken").GetString()!,
                        step.GetProperty("refreshToken").GetString(),
                        step.GetProperty("expiresAt").GetUInt64(),
                        "identify"));
                    Assert.Equal(step.GetProperty("expectedSignedIn").GetBoolean(), session.IsSignedIn());
                    break;
                case "signOut":
                    Assert.Equal(step.GetProperty("expectedRevokedToken").GetString(), session.SignOut());
                    Assert.Equal(step.GetProperty("expectedSignedIn").GetBoolean(), session.IsSignedIn());
                    break;
                case "ensureValidToken":
                    AssertEnsureOutcome(session.EnsureValidToken(step.GetProperty("nowSecs").GetUInt64()), step);
                    break;
                case "forceRefresh":
                    AssertEnsureOutcome(session.ForceRefresh(), step);
                    break;
                case "completeRefresh":
                    var applied = session.CompleteRefresh(
                        step.GetProperty("epoch").GetUInt64(),
                        new Ffi.OAuthTokens(
                            step.GetProperty("accessToken").GetString()!,
                            step.GetProperty("refreshToken").GetString(),
                            step.GetProperty("expiresAt").GetUInt64(),
                            "identify"));
                    Assert.Equal(step.GetProperty("expectedApplied").GetBoolean(), applied is not null);
                    break;
                case "shouldRetryOAuthExpired":
                    Assert.Equal(
                        step.GetProperty("expectedRetry").GetBoolean(),
                        session.ShouldRetryOauthExpired());
                    break;
                default:
                    Assert.Fail("Unexpected OAuth trace op.");
                    break;
            }
        }
    }

    private static void AssertEnsureOutcome(Ffi.EnsureTokenOutcome outcome, JsonElement step)
    {
        switch (step.GetProperty("expectedAction").GetString())
        {
            case "ready":
                var ready = Assert.IsType<Ffi.EnsureTokenOutcome.Ready>(outcome);
                Assert.Equal(step.GetProperty("expectedToken").GetString(), ready.AccessToken);
                break;
            case "start_refresh":
                var start = Assert.IsType<Ffi.EnsureTokenOutcome.StartRefresh>(outcome);
                Assert.Equal(step.GetProperty("expectedEpoch").GetUInt64(), start.Epoch);
                break;
            case "await_in_flight_refresh":
                var awaitRefresh = Assert.IsType<Ffi.EnsureTokenOutcome.AwaitInFlightRefresh>(outcome);
                Assert.Equal(step.GetProperty("expectedEpoch").GetUInt64(), awaitRefresh.Epoch);
                Assert.Equal(step.GetProperty("expectedWaiters").GetUInt64(), awaitRefresh.Waiters);
                break;
            default:
                _ = Assert.IsType<Ffi.EnsureTokenOutcome.NeedsSignIn>(outcome);
                break;
        }
    }

    private static void RunWatchTrace(JsonElement trace)
    {
        using var watch = new Ffi.WatchReducerHandle();
        foreach (var step in trace.GetProperty("steps").EnumerateArray())
        {
            Ffi.WatchEventInput input = step.GetProperty("op").GetString() switch
            {
                "start" => new Ffi.WatchEventInput.Start(),
                "ticketIssued" => new Ffi.WatchEventInput.TicketIssued(step.GetProperty("ticket").GetString()!),
                "ticketRejectedAuth" => new Ffi.WatchEventInput.TicketRejectedAuth(),
                "ticketTransientError" => new Ffi.WatchEventInput.TicketTransientError(),
                "socketOpen" => new Ffi.WatchEventInput.SocketOpen(),
                "frameWatching" => new Ffi.WatchEventInput.Frame(new Ffi.WatchEvent.Watching()),
                "frameChanged" => new Ffi.WatchEventInput.Frame(new Ffi.WatchEvent.Changed()),
                "frameError" => new Ffi.WatchEventInput.Frame(
                    new Ffi.WatchEvent.Error(step.GetProperty("message").GetString()!)),
                "malformedFrame" => new Ffi.WatchEventInput.MalformedFrame(),
                "socketClosed" => new Ffi.WatchEventInput.SocketClosed(),
                "retryTimerFired" => new Ffi.WatchEventInput.RetryTimerFired(),
                _ => new Ffi.WatchEventInput.Stop(),
            };
            var transition = watch.Step(input);
            switch (step.GetProperty("expectedPhase").GetString())
            {
                case "connecting":
                    _ = Assert.IsType<Ffi.WatchStatus.Connecting>(transition.Status);
                    break;
                case "live":
                    _ = Assert.IsType<Ffi.WatchStatus.Live>(transition.Status);
                    break;
                case "disconnected":
                    var disc = Assert.IsType<Ffi.WatchStatus.Disconnected>(transition.Status);
                    Assert.Equal(step.GetProperty("expectedDelayMs").GetUInt64(), disc.DelayMs);
                    break;
                default:
                    _ = Assert.IsType<Ffi.WatchStatus.Stopped>(transition.Status);
                    break;
            }

            var expectedEffects = step.GetProperty("expectedEffects").EnumerateArray().ToArray();
            Assert.Equal(expectedEffects.Length, transition.Effects.Length);
            for (var i = 0; i < expectedEffects.Length; i++)
            {
                AssertWatchEffect(expectedEffects[i], transition.Effects[i]);
            }
        }
    }

    private static void AssertWatchEffect(JsonElement expected, Ffi.WatchEffect actual)
    {
        if (expected.ValueKind == JsonValueKind.String)
        {
            _ = expected.GetString() switch
            {
                "fetch_ticket" => (Ffi.WatchEffect)Assert.IsType<Ffi.WatchEffect.FetchTicket>(actual),
                "open_socket" => Assert.IsType<Ffi.WatchEffect.OpenSocket>(actual),
                "close_socket" => Assert.IsType<Ffi.WatchEffect.CloseSocket>(actual),
                _ => Assert.IsType<Ffi.WatchEffect.RefreshCatalog>(actual),
            };

            return;
        }

        if (expected.TryGetProperty("send_watch", out var ticket))
        {
            var send = Assert.IsType<Ffi.WatchEffect.SendWatch>(actual);
            Assert.Equal(ticket.GetString(), send.Ticket);
            return;
        }

        var retry = Assert.IsType<Ffi.WatchEffect.ScheduleRetry>(actual);
        Assert.Equal(expected.GetProperty("schedule_retry").GetUInt64(), retry.DelayMs);
    }

    private static void RunSyncTrace(JsonElement trace)
    {
        using var sync = new Ffi.CatalogSyncHandle();
        foreach (var step in trace.GetProperty("steps").EnumerateArray())
        {
            switch (step.GetProperty("op").GetString())
            {
                case "selectGuild":
                    Assert.Equal(
                        step.GetProperty("expectedSwitched").GetBoolean(),
                        sync.SelectGuild(step.GetProperty("guildId").GetString()!));
                    Assert.Equal(step.GetProperty("expectedEpoch").GetUInt64(), sync.CatalogEpoch());
                    if (step.TryGetProperty("expectedPendingNav", out var pending))
                    {
                        Assert.Equal(pending.GetString(), sync.PendingNav());
                    }

                    break;
                case "beginCatalogLoad":
                    Assert.Equal(step.GetProperty("expectedEpoch").GetUInt64(), sync.BeginCatalogLoad());
                    break;
                case "applyCatalogPage":
                    var page = new Ffi.CatalogPage("ok", [], true, false);
                    Assert.Equal(
                        step.GetProperty("expectedApplied").GetBoolean(),
                        sync.ApplyCatalogPage(step.GetProperty("epoch").GetUInt64(), page));
                    break;
                case "toggleSelect":
                    Assert.Equal(
                        step.GetProperty("expectedChanged").GetBoolean(),
                        sync.ToggleSelect(step.GetProperty("emoteId").GetString()!));
                    Assert.Equal(
                        [.. step.GetProperty("expectedSelected").EnumerateArray().Select(static x => x.GetString()!)],
                        sync.SelectedIds());
                    break;
                case "applyBatchResult":
                    var results = step.GetProperty("results").EnumerateArray().Select(static r =>
                        new Ffi.EmoteChange(
                            r.GetProperty("emoteId").GetString()!,
                            r.GetProperty("ok").GetBoolean(),
                            r.GetProperty("message").GetString()!)).ToArray();
                    var summary = sync.ApplyBatchResult(results);
                    Assert.Equal(
                        [.. step.GetProperty("expectedSelected").EnumerateArray().Select(static x => x.GetString()!)],
                        summary.RemainingSelected);
                    break;
                case "editSettings":
                    sync.EditSettings();
                    Assert.Equal(step.GetProperty("expectedDirty").GetBoolean(), sync.DirtySettings());
                    break;
                case "saveOrDiscardSettings":
                    var target = sync.SaveOrDiscardSettings(step.GetProperty("proceedPending").GetBoolean());
                    Assert.Equal(step.GetProperty("expectedTarget").GetString(), target);
                    Assert.Equal(step.GetProperty("expectedGuild").GetString(), sync.GuildId());
                    Assert.Equal(step.GetProperty("expectedDirty").GetBoolean(), sync.DirtySettings());
                    if (step.TryGetProperty("expectedSelected", out var sel))
                    {
                        Assert.Equal(
                            [.. sel.EnumerateArray().Select(static x => x.GetString()!)],
                            sync.SelectedIds());
                    }

                    break;
                default:
                    Assert.Fail("Unexpected sync trace op.");
                    break;
            }
        }
    }

    private static void RunDiscoveryCacheTrace(JsonElement trace)
    {
        using var cache = new Ffi.DiscoveryCacheHandle(120, 32);
        foreach (var step in trace.GetProperty("steps").EnumerateArray())
        {
            switch (step.GetProperty("op").GetString())
            {
                case "beginRequest":
                    Assert.Equal(step.GetProperty("expectedTicket").GetUInt64(), cache.BeginRequest());
                    break;
                case "applyPage":
                    var filter = new Ffi.EmoteFilter(
                        step.GetProperty("query").GetString()!,
                        "",
                        Ffi.MotionFilter.Any,
                        Ffi.OverlayFilter.Any,
                        false,
                        true,
                        12);
                    var emotes = step.GetProperty("ids").EnumerateArray().Select(static id =>
                        new Ffi.DiscoveryEmote(id.GetString()!, "Name", "/7tv-cdn/e", null, false, false, []))
                        .ToArray();
                    var page = new Ffi.DiscoveryPage(step.GetProperty("pageCount").GetUInt32(), emotes);
                    var applied = cache.ApplyPage(
                        step.GetProperty("ticket").GetUInt64(),
                        Ffi.DiscoveryMode.Trending,
                        filter,
                        step.GetProperty("page").GetUInt32(),
                        page,
                        step.GetProperty("nowSecs").GetUInt64());
                    var expectedApplied = step.GetProperty("expectedApplied").GetBoolean();
                    Assert.Equal(expectedApplied, applied is not null);
                    if (expectedApplied)
                    {
                        Assert.Equal(
                            [.. step.GetProperty("expectedIds").EnumerateArray().Select(static x => x.GetString()!)],
                            [.. applied!.Select(static e => e.Id)]);
                    }

                    break;
                case "tryCached":
                    var cacheFilter = new Ffi.EmoteFilter(
                        step.GetProperty("query").GetString()!,
                        "",
                        Ffi.MotionFilter.Any,
                        Ffi.OverlayFilter.Any,
                        false,
                        true,
                        12);
                    var hit = cache.TryApplyCached(
                        Ffi.DiscoveryMode.Trending,
                        cacheFilter,
                        step.GetProperty("nowSecs").GetUInt64());
                    var expectedHit = step.GetProperty("expectedHit").GetBoolean();
                    Assert.Equal(expectedHit, hit is not null);
                    if (expectedHit)
                    {
                        Assert.Equal(
                            [.. step.GetProperty("expectedIds").EnumerateArray().Select(static x => x.GetString()!)],
                            [.. hit!.Select(static e => e.Id)]);
                    }

                    break;
                default:
                    Assert.Fail("Unexpected discovery cache op.");
                    break;
            }
        }
    }

    private static void RunGuessSessionTrace(JsonElement trace)
    {
        var maxAutoReconnect = trace.GetProperty("maxAutoReconnect").GetUInt32();
        using var guess = new Ffi.GuessStateHandle(maxAutoReconnect);
        foreach (var step in trace.GetProperty("steps").EnumerateArray())
        {
            switch (step.GetProperty("op").GetString())
            {
                case "beginJoin":
                    _ = guess.BeginJoin(step.GetProperty("room").GetString()!);
                    Assert.Equal(step.GetProperty("expectedGeneration").GetUInt64(), guess.Generation());
                    Assert.Equal(step.GetProperty("expectedConnected").GetBoolean(), guess.Connected());
                    break;
                case "joined":
                    guess.Joined(step.GetProperty("room").GetString()!, step.GetProperty("userId").GetString());
                    Assert.Equal(step.GetProperty("expectedGeneration").GetUInt64(), guess.Generation());
                    Assert.Equal(step.GetProperty("expectedConnected").GetBoolean(), guess.Connected());
                    break;
                case "joinFailed":
                    Assert.Null(guess.JoinFailed(step.GetProperty("message").GetString()!));
                    Assert.Equal(step.GetProperty("expectedGeneration").GetUInt64(), guess.Generation());
                    Assert.Equal(step.GetProperty("expectedNotice").GetString(), guess.Notice());
                    break;
                case "onMessage":
                    var msg = Ffi.BotgeClientUniffiMethods.ParseGameMessage(step.GetProperty("message").GetRawText());
                    _ = guess.OnMessage(step.GetProperty("generation").GetUInt64(), msg);
                    AssertGuessStepAssertions(guess, step);
                    break;
                case "setDraft":
                    guess.SetDraft(step.GetProperty("text").GetString()!);
                    Assert.Equal(step.GetProperty("expectedDraft").GetString(), guess.Draft());
                    break;
                case "prepareSubmit":
                    Assert.Equal(step.GetProperty("expectedSubmitted").GetString(), guess.PrepareSubmit());
                    Assert.Equal(step.GetProperty("expectedDraft").GetString(), guess.Draft());
                    Assert.Equal(step.GetProperty("expectedWasWrong").GetBoolean(), guess.WasWrong());
                    break;
                case "onDisconnect":
                    var delay = guess.OnDisconnect(
                        step.GetProperty("generation").GetUInt64(),
                        step.GetProperty("reason").GetString()!);
                    var expectedDelay = step.GetProperty("expectedRetryDelayMs").ValueKind == JsonValueKind.Null
                        ? (ulong?)null
                        : step.GetProperty("expectedRetryDelayMs").GetUInt64();
                    Assert.Equal(expectedDelay, delay);
                    Assert.Equal(step.GetProperty("expectedGeneration").GetUInt64(), guess.Generation());
                    if (step.TryGetProperty("expectedNotice", out var noticeProp))
                    {
                        Assert.Equal(noticeProp.GetString(), guess.Notice());
                    }

                    break;
                case "leave":
                    _ = guess.Leave();
                    Assert.Equal(step.GetProperty("expectedGeneration").GetUInt64(), guess.Generation());
                    Assert.Equal(step.GetProperty("expectedConnected").GetBoolean(), guess.Connected());
                    Assert.Null(guess.Room());
                    break;
                default:
                    Assert.Fail("Unexpected guess trace op.");
                    break;
            }
        }
    }

    private static void AssertGuessStepAssertions(Ffi.GuessStateHandle guess, JsonElement step)
    {
        if (step.TryGetProperty("expectedWasWrong", out var wasWrong))
        {
            Assert.Equal(wasWrong.GetBoolean(), guess.WasWrong());
        }

        if (step.TryGetProperty("expectedIsPlaying", out var isPlaying))
        {
            Assert.Equal(isPlaying.GetBoolean(), guess.IsPlaying());
        }

        if (step.TryGetProperty("expectedNeedsLeaveConfirmation", out var leaveConfirm))
        {
            Assert.Equal(leaveConfirm.GetBoolean(), guess.NeedsLeaveConfirmation());
        }

        if (step.TryGetProperty("expectedGeneration", out var gen))
        {
            Assert.Equal(gen.GetUInt64(), guess.Generation());
        }

        if (step.TryGetProperty("expectedConnected", out var connected))
        {
            Assert.Equal(connected.GetBoolean(), guess.Connected());
        }

        if (step.TryGetProperty("expectedNotice", out var notice))
        {
            Assert.Equal(notice.GetString(), guess.Notice());
        }
    }

    private static string ReadFixture(string folder, string name)
    {
        var directory = new DirectoryInfo(AppContext.BaseDirectory);
        while (directory is not null && !File.Exists(Path.Join(directory.FullName, "Cargo.toml")))
        {
            directory = directory.Parent;
        }

        Assert.NotNull(directory);
        return File.ReadAllText(Path.Join(directory.FullName, "tests", "fixtures", folder, name));
    }

    private sealed class ThrowingHttpHandler(Func<Exception> factory) : HttpMessageHandler
    {
        protected override Task<HttpResponseMessage> SendAsync(
            HttpRequestMessage request,
            CancellationToken cancellationToken) =>
            Task.FromException<HttpResponseMessage>(factory());
    }
}
